FROM python:3.13-slim
WORKDIR /app
RUN pip install --no-cache-dir 'cryptography>=42'
COPY proxycheck.py farm.py fleet.py typist.py typists.json profmgr.py holdings.py market.py secrets_store.py notify.py server.py index.html shell.html logo.png favicon.png favicon.ico hyeong.png meso.png scroll.png setup.cmd ./
ENV PYTHONUNBUFFERED=1
USER nobody
CMD ["python", "server.py"]
