# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
FROM ubuntu:24.04@sha256:541f4bc68ba6724c7bbf055e3f8e9fd1be134f690a5521a22e7904249ed82f09
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git python3 time build-essential \
    && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
WORKDIR /work
COPY ci/setup-elan.sh /work/ci/setup-elan.sh
COPY lean-toolchain /work/lean-toolchain
RUN bash ci/setup-elan.sh && chmod -R a+rX /opt/elan
COPY . /work
CMD ["bash", "-c", "lake exe cache get && lake build && lake build TruthGate"]
