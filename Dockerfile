FROM python:3.12-alpine

WORKDIR /app
COPY --chmod=755 ta_nfo.py scheduler.py /app/
USER 10001:10001
ENV PYTHONUNBUFFERED=1
ENTRYPOINT ["python3", "/app/scheduler.py"]
