#!/usr/bin/env bash
# Run from proof85/lean in a clean checkout. Only transfer build products
# between jobs of this run. No previous build or external cache is an input.
set -euo pipefail
export LC_ALL=C
ulimit -s 65536 2>/dev/null || ulimit -s hard
common=(Direct.History Direct.Small Direct.Barriers)
designs=(+Direct.Assemble:dynlib +Direct.GainDesign:dynlib +Direct.DebutDesign:dynlib)
mapfile -t tips < <(awk '/^import Direct\.Checks\./ {print $2}' \
  Direct/Bodies.lean Direct/GainPart0.lean Direct/DebutPart0.lean)
[[ ${#tips[@]} == 13 ]]
dir="${RUNNER_TEMP:?}/proof"
mkdir -p "$dir"

files() {
  find .lake/build -type f | sort
}

# A chain adds files to the common build. Never ship duplicate copies or
# allow a later job to silently replace a previously checked module.
save() {
  files | comm -13 "$dir/before" - > "$dir/added"
  grep '\.olean$' "$dir/added" | xargs sha256sum > "$dir/$1.sha256"
  tar -czf "$dir/$1.tar.gz" -T "$dir/added"
  wc -l "$dir/$1.sha256"
}

restore() {
  local name
  for name in "$@"; do
    tar -xkf "$dir/$name.tar.gz"
    sha256sum -c --quiet "$dir/$name.sha256"
  done
}

case "${1:?expected common, chain, verify or replay}" in
  common)
    make -C .. prepare
    lake build "${common[@]}" "${designs[@]}"
    : > "$dir/before"
    save common
    printf 'tips=%s\n' "$(jq -cn --args '$ARGS.positional' "${tips[@]}")" >> "$GITHUB_OUTPUT"
    printf 'roots=%s\n' "$(jq -cn --args '$ARGS.positional' "${common[@]}" "${tips[@]}")" >> "$GITHUB_OUTPUT"
    ;;
  chain)
    make -C .. prepare
    restore common
    files > "$dir/before"
    lake build "+$2:dynlib"
    sha256sum -c --quiet "$dir/common.sha256"
    save "$2"
    ;;
  verify)
    [[ "$FRESH_ROOTS" == "${common[*]} ${tips[*]}" ]]
    make -C .. prepare
    restore common "${tips[@]}"
    lake --rehash --no-build build "${common[@]}" "${tips[@]}"
    make -C .. verify-lean | tee "$dir/build.log"
    python3 ../../scripts/check_history.py --trust-log "$dir/build.log"
    grep -Fxq 'Exhaustive count including the empty stack 409114' "$dir/build.log"
    grep -Fxq 'Passed all 44 challenge representatives under the 8/5 cap' "$dir/build.log"
    grep -Fxq 'All traversal and replay tests passed' "$dir/build.log"
    sha256sum -c --quiet "$dir"/*.sha256
    lake env lean ../tools/Replay.lean
    ;;
  replay)
    restore common
    if [[ "$2" == Direct.Checks.* ]]; then restore "$2"; fi
    echo "Starting fresh kernel replay of $2 and its imports"
    time lake env leanchecker -v --fresh "$2"
    ;;
  *) exit 2 ;;
esac
