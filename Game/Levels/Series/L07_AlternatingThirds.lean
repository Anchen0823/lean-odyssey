import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 7
Title "求一个交错级数"
Introduction "工程师调整了修正算法：每轮将误差乘以 −1/3，因此符号不断交替，绝对值逐步变小。\n\n几何级数允许负公比，但需要检查公比的绝对值小于 1。先证明范数条件，再利用一般几何级数公式并计算具体和值。"

Statement : HasSum (fun n : ℕ => (-(1/3:ℝ))^n) (3/4:ℝ) := by
  Hint "用 `Real.norm_eq_abs`、`abs_neg` 与 `norm_num` 证明 `‖(-(1/3:ℝ))‖ < 1`。"
  Hint (hidden := true) "将范数证明交给 `hasSum_geometric_of_norm_lt_one`，再用 `convert ... using 1 <;> norm_num` 核对和值。"
  have h : ‖(-(1/3:ℝ))‖ < 1 := by rw [Real.norm_eq_abs,abs_neg]; norm_num
  convert hasSum_geometric_of_norm_lt_one h using 1 <;> norm_num

Conclusion "负公比 −1/3 的几何级数绝对收敛，和值为 3/4。收敛由公比的大小控制，不要求所有项都具有相同符号。"

/-- 当公比的范数小于一时获得几何和证书。 -/
TheoremDoc hasSum_geometric_of_norm_lt_one as "hasSum_geometric_of_norm_lt_one" in "极限与级数"

/-- 把现有证书转为目标题面，并分别处理留下的等式。 -/
TacticDoc convert

/-- 实数的范数就是其绝对值。 -/
TheoremDoc Real.norm_eq_abs as "Real.norm_eq_abs" in "极限与级数"
NewTactic convert
NewTheorem hasSum_geometric_of_norm_lt_one Real.norm_eq_abs
