import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 7
Title "可导性传递数列极限"
Introduction "把可导证书转成连续性，再复用数列极限的传递规则。\n\n相关练习：[按取值点组合导数证书](../derivatives/6)。"

Statement (f : ℝ → ℝ) (u : ℕ → ℝ) (a m : ℝ) (hf : HasDerivAt f m a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  Hint "先取得 hf.continuousAt。该点的连续性就是邻域滤子之间的收敛关系。输入 `exact hf.continuousAt.tendsto.comp hu`。"
  Hint (hidden := true) "可将 hf.continuousAt.tendsto 与 hu 复合。"
  exact hf.continuousAt.tendsto.comp hu

Conclusion "有一阶近似的函数不会破坏该点的数列极限。"

/-- 点可导蕴含在该点连续。 -/
TheoremDoc HasDerivAt.continuousAt as "HasDerivAt.continuousAt" in "微分与积分"
NewTheorem HasDerivAt.continuousAt
