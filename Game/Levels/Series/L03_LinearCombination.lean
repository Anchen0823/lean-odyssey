import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 3
Title "两条误差序列的线性组合"
Introduction "把两条具有无穷和证书的误差流按实数系数组合，为新流给出和的证书。\n\n相关练习：[如何确定一个无穷和](../series/2)。"

Statement (f g : ℕ → ℝ) (a b u v : ℝ) (hf : HasSum f u) (hg : HasSum g v) : HasSum (fun n => a*f n+b*g n) (a*u+b*v) := by
  Hint "先分别把系数乘入，再相加。"
  Hint (hidden := true) "HasSum.mul_left 与 HasSum.add 保留完整的收敛证据。 输入 `exact (hf.mul_left a).add (hg.mul_left b)`。"
  exact (hf.mul_left a).add (hg.mul_left b)

Conclusion "有限个无穷和可以按固定实系数叠加。"

/-- 用固定系数缩放无穷和证书。 -/
TheoremDoc HasSum.mul_left as "HasSum.mul_left" in "极限与级数"

/-- 把两个级数逐项相加。 -/
TheoremDoc HasSum.add as "HasSum.add" in "极限与级数"
NewTheorem HasSum.mul_left HasSum.add
