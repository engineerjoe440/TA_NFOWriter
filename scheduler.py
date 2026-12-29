#!/usr/bin/env python3
"""Run TA_NFOWriter immediately and then at a configured interval."""
import argparse
import json
import math
import os
import signal
import subprocess
import sys
import threading
from pathlib import Path


SCRIPT = Path(__file__).resolve().with_name("ta_nfo.py")
DEFAULT_CONFIG = "/config/config.json"
DEFAULT_INTERVAL = 86400

STRING_OPTIONS = {
    "view_library": "--view-library",
    "link_root": "--link-root",
    "log": "--log",
    "jellyfin_url": "--jellyfin-url",
}
CHOICE_OPTIONS = {
    "episode_format": ("--episode-format", {"legacy", "standard"}),
    "episode_numbering": ("--episode-numbering", {"original", "sequential"}),
    "link_type": ("--link-type", {"symlink", "hard"}),
}
BOOLEAN_OPTIONS = {
    name: "--" + name.replace("_", "-")
    for name in ("cleanup", "overwrite", "dry_run", "migrate_names", "no_match_owner",
                 "quiet", "progress", "playlists", "in_place")
}
NUMBER_OPTIONS = {
    "min_age": ("--min-age", False, 0),
    "channel_refresh_days": ("--channel-refresh-days", False, 0),
    "workers": ("--workers", True, 1),
}
ALLOWED_KEYS = ({"library", "view_dir", "interval_seconds"} | STRING_OPTIONS.keys()
                | CHOICE_OPTIONS.keys() | BOOLEAN_OPTIONS.keys() | NUMBER_OPTIONS.keys())


def is_number(value):
    return type(value) is int or (type(value) is float and math.isfinite(value))


def load_config(path):
    with open(path, encoding="utf-8") as file:
        config = json.load(file)
    if not isinstance(config, dict):
        raise ValueError("configuration must be a JSON object")
    unknown = config.keys() - ALLOWED_KEYS
    if unknown:
        raise ValueError("unknown configuration keys: " + ", ".join(sorted(unknown)))

    interval = config.get("interval_seconds", DEFAULT_INTERVAL)
    if not is_number(interval) or not 0 < interval <= threading.TIMEOUT_MAX:
        raise ValueError("interval_seconds must be a positive finite number within the system timeout limit")

    for key in ("library", "view_dir"):
        value = config.get(key)
        if key == "view_dir" and value is None and config.get("in_place") is True:
            continue
        if not isinstance(value, str) or not value or "\0" in value or not os.path.isabs(value):
            raise ValueError(f"{key} must be an absolute path")

    args = [config["library"]]
    if config.get("view_dir") is not None:
        args.extend(("--view-dir", config["view_dir"]))
    for key, option in STRING_OPTIONS.items():
        if key in config:
            value = config[key]
            if not isinstance(value, str) or not value or "\0" in value:
                raise ValueError(f"{key} must be a non-empty string")
            args.extend((option, value))
    for key, (option, choices) in CHOICE_OPTIONS.items():
        if key in config:
            value = config[key]
            if not isinstance(value, str) or value not in choices:
                raise ValueError(f"{key} must be one of {', '.join(sorted(choices))}")
            args.extend((option, value))
    for key, option in BOOLEAN_OPTIONS.items():
        if key in config:
            if type(config[key]) is not bool:
                raise ValueError(f"{key} must be true or false")
            if config[key]:
                args.append(option)
    for key, (option, integer, minimum) in NUMBER_OPTIONS.items():
        if key in config:
            value = config[key]
            valid_type = type(value) is int if integer else is_number(value)
            if not valid_type or value < minimum:
                raise ValueError(f"{key} must be {'an integer' if integer else 'a number'} >= {minimum}")
            args.extend((option, str(value)))

    if config.get("in_place"):
        incompatible = ("view_dir", "view_library", "link_root", "playlists", "migrate_names")
        if (any(config.get(key) for key in incompatible) or config.get("link_type", "symlink") != "symlink"
                or config.get("episode_format", "legacy") != "legacy"
                or config.get("episode_numbering", "original") != "original"):
            raise ValueError("in_place cannot be combined with view options, playlists, or migration")
    elif config.get("link_type") == "hard" and config.get("link_root"):
        raise ValueError("link_root applies only to symbolic links")
    return interval, args


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", default=os.environ.get("TA_NFO_CONFIG", DEFAULT_CONFIG),
                        help="JSON configuration file (default: %(default)s)")
    parser.add_argument("--once", action="store_true", help="run once and return the script's exit status")
    args = parser.parse_args(argv)
    stopped = threading.Event()
    child = None

    def stop(signum, frame):
        stopped.set()
        if child is not None and child.poll() is None:
            try:
                child.send_signal(signal.SIGINT)
            except ProcessLookupError:
                pass

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    interval = None
    while not stopped.is_set():
        try:
            interval, command = load_config(args.config)
        except (OSError, ValueError) as error:
            print(f"error: cannot load {args.config}: {error}", file=sys.stderr, flush=True)
            if interval is None or args.once:
                return 1
        else:
            print("starting TA_NFOWriter run", flush=True)
            try:
                child = subprocess.Popen([sys.executable, "-u", str(SCRIPT), *command])
                if stopped.is_set() and child.poll() is None:
                    try:
                        child.send_signal(signal.SIGINT)
                    except ProcessLookupError:
                        pass
                status = child.wait()
            except OSError as error:
                print(f"error: cannot start TA_NFOWriter: {error}", file=sys.stderr, flush=True)
                status = 1
            finally:
                child = None
            if stopped.is_set():
                break
            print(f"TA_NFOWriter run finished with exit status {status}", flush=True)
            if args.once:
                return status
        if not stopped.is_set():
            print(f"next run in {interval:g} seconds", flush=True)
            stopped.wait(interval)
    return 0


if __name__ == "__main__":
    sys.exit(main())
