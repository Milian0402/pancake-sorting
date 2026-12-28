import rate.SharpDiameter
import mean.MeanSharp

/-!
# Burnt pancake distances

Both theorems use the signed prefix reversals defined in Limit.lean.

* `BurntLimit.Rate.burnt_pancake_theorem` identifies the graph diameter
  and proves its limit and quantitative error bound.
* `BurntMean.signed_mean` bounds the sum of the minimum sorting distances
  over all signed permutations. The sample contains each stack once.

The statements clear denominators and use integer binary logarithms.
-/
