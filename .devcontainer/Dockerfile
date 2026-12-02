FROM mcr.microsoft.com/devcontainers/javascript-node:26-bookworm

# Place the runtime next to the course under /workspaces, as required by lean4game.
COPY lean-toolchain /tmp/lean-toolchain
COPY .devcontainer/fetch-runtime.sh .devcontainer/lean4game-revision /tmp/odyssey-runtime/
RUN mkdir -p /workspaces \
  && bash /tmp/odyssey-runtime/fetch-runtime.sh /workspaces/leangame \
  && chown -R node:node /workspaces/leangame

USER node

# the browser for the tests of the game server is not needed
RUN cd /workspaces/leangame && CYPRESS_INSTALL_BINARY=0 npm ci && npm cache clean --force

# Install the pinned Lean toolchain in the image before the student workspace is mounted.
RUN curl https://elan.lean-lang.org/elan-init.sh -sSf \
  | sh -s -- -y --default-toolchain "$(cat /tmp/lean-toolchain)"
ENV PATH="/home/node/.elan/bin:${PATH}"
RUN elan toolchain install "$(cat /tmp/lean-toolchain)" && lake --version
