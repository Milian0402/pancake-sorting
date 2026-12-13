#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

SHARDS="${SHARDS:-16}"
STATE_CAP="${STATE_CAP:-6000000}"
SECONDS_CAP="${SECONDS_CAP:-2400}"
OUT_DIR="${OUT_DIR:-data}"

mkdir -p "$OUT_DIR"

for ((index=0; index<SHARDS; index++)); do
  output="$OUT_DIR/post_p2_exact_shard_$(printf '%02d' "$index").json"
  echo "[record-1799/1100] shard $index/$SHARDS -> $output"
  PYTHONHASHSEED=0 python3 src/search_post_p2_exact_closure.py \
    --shard-index "$index" \
    --shard-count "$SHARDS" \
    --state-cap "$STATE_CAP" \
    --seconds-cap "$SECONDS_CAP" \
    --output "$output"
done

PYTHONHASHSEED=0 python3 src/verify_record_1799_1100_gate.py \
  "$OUT_DIR"/post_p2_exact_shard_*.json \
  --full \
  --json-out "$OUT_DIR/record_1799_1100_gate.json"
