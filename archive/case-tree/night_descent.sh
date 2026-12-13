#!/bin/sh
# Night descent: walk the clean ladder rung by rung, verifying every
# feasible closure through all three layers before it counts. Single
# process, bounded budgets, guarded. Output in data/night1/.
set -u
cd "$(dirname "$0")"
OUT=data/night1
RUNGS="12_16_7_4 12_16_7_5 18_24_11_4 18_24_11_5 13_18_8_4 13_18_8_5 8_11_5_5 12_16_7_6 18_24_11_6"
for R in $RUNGS; do
  A=$(echo $R | cut -d_ -f1); B=$(echo $R | cut -d_ -f2)
  C=$(echo $R | cut -d_ -f3); K=$(echo $R | cut -d_ -f4)
  BUDGET=12000000
  [ "$K" = "6" ] && BUDGET=20000000
  CERT=$OUT/cert_${R}.tsv
  if grep -q '"verdict"' $OUT/solve_${R}.json 2>/dev/null; then
    continue  # rung already decided in an earlier invocation
  fi
  if pgrep -f "reveal_core lazy $A $B $C $K " >/dev/null 2>&1; then
    echo "rung $A/$C cap $K still running - leaving it alone" >> $OUT/log.txt
    exit 0  # a live solver owns this rung; try again next cycle
  fi
  rm -f $OUT/solve_${R}.json  # stale partial from a killed invocation
  echo "=== rung $A/$C cap $K budget $BUDGET ===" >> $OUT/log.txt
  free_pct=$(memory_pressure -Q 2>/dev/null | awk -F': ' '/percentage/ {print $2}' | tr -d '% ')
  [ "${free_pct:-50}" -lt 10 ] && echo "LOW MEMORY - stopping" >> $OUT/log.txt && break
  ./reveal_core lazy $A $B $C $K 64 $BUDGET 4096 - $CERT clean \
      > $OUT/solve_${R}.json 2>&1
  VERDICT=$(grep -o '"verdict": "[a-z]*"' $OUT/solve_${R}.json | tail -1)
  echo "solver: $VERDICT" >> $OUT/log.txt
  case "$VERDICT" in *feasible*)
    case "$VERDICT" in *infeasible*) continue;; esac
    PYTHONHASHSEED=0 python3 src/verify_reveal_game.py $CERT \
        --singleton $A --block $B --flip-cost $C --credit-cap 999999 --clean \
        > $OUT/verify_${R}.json 2>&1 \
      && echo "verifier: PASS" >> $OUT/log.txt \
      || { echo "verifier: FAIL" >> $OUT/log.txt; continue; }
    PYTHONHASHSEED=0 python3 src/model_check_reveal_policy.py $CERT \
        --singleton $A --block $B --flip-cost $C --min-n 4 --max-n 8 --clean \
        > $OUT/model_${R}.json 2>&1 \
      && echo "model check: PASS -> RUNG $A/$C CAP $K FULLY VERIFIED" >> $OUT/log.txt \
      || echo "model check: FAIL" >> $OUT/log.txt
  ;; esac
done
echo "night descent complete" >> $OUT/log.txt
