"""Tests for the container scheduler and JSON configuration."""
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

import scheduler
from test_ta_nfo import CHAN, full_items, mp4_bytes


class ConfigTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name) / "config.json"

    def config(self, **values):
        content = {"library": "/media/source", "view_dir": "/media/view"}
        content.update(values)
        self.path.write_text(json.dumps(content))
        return scheduler.load_config(self.path)

    def test_named_options_map_to_script_arguments(self):
        interval, args = self.config(interval_seconds=30, episode_format="standard",
                                     episode_numbering="sequential", cleanup=True, overwrite=False,
                                     min_age=0, workers=4, link_root="/media/source")
        self.assertEqual(interval, 30)
        self.assertEqual(args, ["/media/source", "--view-dir", "/media/view", "--link-root", "/media/source",
                                "--episode-format", "standard", "--episode-numbering", "sequential",
                                "--cleanup", "--min-age", "0", "--workers", "4"])

    def test_invalid_configuration_is_rejected(self):
        cases = ({"library": "relative"}, {"view_dir": ""}, {"unknown": True},
                 {"interval_seconds": 0}, {"interval_seconds": True}, {"interval_seconds": float("inf")},
                 {"interval_seconds": 10 ** 400},
                 {"cleanup": "false"}, {"workers": 0}, {"workers": 1.5}, {"min_age": -1},
                 {"episode_numbering": "wrong"}, {"in_place": True}, {"link_type": []},
                 {"link_type": "hard", "link_root": "/other"})
        for invalid in cases:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                self.config(**invalid)

    def test_in_place_without_view_is_supported(self):
        self.path.write_text(json.dumps({"library": "/media/source", "in_place": True}))
        _, args = scheduler.load_config(self.path)
        self.assertEqual(args, ["/media/source", "--in-place"])

    def test_configuration_rejects_non_object(self):
        self.path.write_text("[]")
        with self.assertRaisesRegex(ValueError, "JSON object"):
            scheduler.load_config(self.path)


class SchedulerIntegrationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = Path(self.tmp.name)
        self.library = root / "library"
        self.channel = self.library / CHAN
        self.channel.mkdir(parents=True)
        self.view = root / "view"
        self.config = root / "config.json"
        self.video = self.channel / "aaaaaaaaaaa.mp4"
        self.original = mp4_bytes(full_items())
        self.video.write_bytes(self.original)
        self.write_config()

    def write_config(self, **options):
        config = {"library": str(self.library), "view_dir": str(self.view), "min_age": 0,
                  "interval_seconds": 0.2, "episode_format": "standard",
                  "episode_numbering": "sequential"}
        config.update(options)
        self.config.write_text(json.dumps(config))

    def start(self, *args):
        proc = subprocess.Popen([sys.executable, "-u", str(scheduler.__file__), "--config", str(self.config), *args],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(self.cleanup_process, proc)
        return proc

    @staticmethod
    def cleanup_process(proc):
        if proc.poll() is None:
            proc.terminate()
        proc.communicate(timeout=10)

    def wait_for(self, predicate, proc):
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if predicate():
                return
            if proc.poll() is not None:
                self.fail(f"scheduler exited unexpectedly: {proc.communicate()}")
            time.sleep(0.05)
        self.fail("timed out waiting for scheduler")

    def links(self):
        return list(self.view.glob("*/Season */*.mp4"))

    def test_once_creates_view_and_propagates_failure(self):
        proc = self.start("--once")
        out, err = proc.communicate(timeout=10)
        self.assertEqual(proc.returncode, 0, (out, err))
        (link,) = self.links()
        self.assertTrue(link.is_symlink())
        self.assertEqual(link.resolve(), self.video)
        self.assertIn("S2026E001", link.name)
        self.assertTrue(link.with_suffix(".nfo").exists())
        self.assertEqual(self.video.read_bytes(), self.original)
        self.write_config(library=str(self.library / "missing"))
        proc = self.start("--once")
        _, err = proc.communicate(timeout=10)
        self.assertEqual(proc.returncode, 1)
        self.assertIn("library folder not found", err)

    def test_reloads_config_and_retries_failed_runs(self):
        self.write_config(library=str(self.library / "missing"))
        proc = self.start()
        time.sleep(0.5)
        self.assertIsNone(proc.poll())
        self.write_config()
        self.wait_for(lambda: len(self.links()) == 1 and self.links()[0].with_suffix(".nfo").exists(), proc)
        self.assertIsNone(proc.poll())
        proc.send_signal(signal.SIGTERM)
        out, err = proc.communicate(timeout=10)
        self.assertEqual(proc.returncode, 0, (out, err))
        self.assertIn("exit status 1", out)
        self.assertIn("library folder not found", err)

    def test_invalid_startup_config_exits_before_running(self):
        self.config.write_text("{bad")
        proc = self.start()
        _, err = proc.communicate(timeout=10)
        self.assertEqual(proc.returncode, 1)
        self.assertIn("cannot load", err)
        self.assertFalse(self.view.exists())

    def test_invalid_reload_skips_run_and_recovers(self):
        proc = self.start()
        self.wait_for(lambda: len(self.links()) == 1 and self.links()[0].with_suffix(".nfo").exists(), proc)
        self.config.write_text("{bad")
        time.sleep(0.7)
        self.assertIsNone(proc.poll())
        second = self.channel / "bbbbbbbbbbb.mp4"
        second.write_bytes(self.original)
        self.write_config()
        self.wait_for(lambda: len(self.links()) == 2, proc)
        proc.send_signal(signal.SIGTERM)
        out, err = proc.communicate(timeout=10)
        self.assertEqual(proc.returncode, 0, (out, err))
        self.assertIn("cannot load", err)

    def test_signal_is_forwarded_to_active_run(self):
        with mock.patch.object(scheduler.signal, "signal") as install, \
                mock.patch.object(scheduler.subprocess, "Popen") as popen:
            child = popen.return_value
            child.poll.return_value = None

            def wait():
                handler = install.call_args_list[0].args[1]
                handler(signal.SIGTERM, None)
                return 130

            child.wait.side_effect = wait
            self.assertEqual(scheduler.main(["--config", str(self.config)]), 0)
            child.send_signal.assert_called_once_with(signal.SIGINT)


if __name__ == "__main__":
    unittest.main()
