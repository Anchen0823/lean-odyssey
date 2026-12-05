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
Introduction "每项变号且大小变为上一项的三分之一。证明该级数的和为四分之三。\n\n`convert h using 1` 尝试用证明 h 来匹配目标，比较一层结构后把差异留作新的等式。逐个解决这些等式，就能使用原来的 h。\n\n相关练习：[缩放几何级数](../series/6)。"

Statement : HasSum (fun n : ℕ => (-(1/3:ℝ))^n) (3/4:ℝ) := by
  Hint "带符号的公比需要检查绝对值。输入 `have h : ‖(-(1/3:ℝ))‖ < 1 := by rw [Real.norm_eq_abs,abs_neg]; norm_num`。"
  Hint (hidden := true) "范数小于一时，和仍为 (1-r)⁻¹。"
  have h : ‖(-(1/3:ℝ))‖ < 1 := by rw [Real.norm_eq_abs,abs_neg]; norm_num
  Hint (strict := true) "将已有结论与当前目标对齐，剩余的差别会成为子目标。"
  Hint (strict := true) (hidden := true) "输入 `convert hasSum_geometric_of_norm_lt_one {h} using 1 <;> norm_num`。"
  convert hasSum_geometric_of_norm_lt_one h using 1 <;> norm_num

Conclusion "负公比也可以控制绝对收敛。"

/-- 当公比的范数小于一时获得几何和证书。 -/
TheoremDoc hasSum_geometric_of_norm_lt_one as "hasSum_geometric_of_norm_lt_one" in "极限与级数"

/-- 把现有证书转为目标题面，并分别处理留下的等式。 -/
TacticDoc convert

/-- 实数的范数就是其绝对值。 -/
TheoremDoc Real.norm_eq_abs as "Real.norm_eq_abs" in "极限与级数"
NewTactic convert
NewTheorem hasSum_geometric_of_norm_lt_one Real.norm_eq_abs
