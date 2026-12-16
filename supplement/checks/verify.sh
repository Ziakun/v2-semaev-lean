#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash verify_audit.sh
bash verify_R7.sh
bash verify_local.sh
echo "All finite checks passed."
