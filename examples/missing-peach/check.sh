#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean --run Audit.lean
