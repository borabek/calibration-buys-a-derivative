#!/bin/sh
# One command that rebuilds the project: ./rebuild.sh, or ./rebuild.sh all. See README.md.
cd "$(dirname "$0")" || exit 1
export PYTHONDONTWRITEBYTECODE=1
exec uv run --quiet --no-project -p 3.12 --with-requirements requirements.txt python rebuild.py "$@"
