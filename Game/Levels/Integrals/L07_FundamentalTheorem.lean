import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 7
Title "由原函数计算定积分"
Introduction "把逐点导数证书和被积函数的连续性传给微积分基本定理。\n\n相关练习：[幂函数积分与一次函数](../integrals/6)。"

Statement (F f : ℝ → ℝ) (a b : ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) : (∫ x in a..b, f x) = F b-F a := by
  Hint "所需的导数只在两端点之间使用，hF 给得更强。输入 `apply intervalIntegral.integral_eq_sub_of_hasDerivAt`。"
  Hint (hidden := true) "应用 intervalIntegral.integral_eq_sub_of_hasDerivAt，分别填入导数与积分性。"
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x _`。"
    intro x _
    Hint (strict := true) "从 `hF` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hF {x}`。"
    exact hF x
  ·
    Hint (strict := true) "从 `hf.intervalIntegrable` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hf.intervalIntegrable _ _`。"
    exact hf.intervalIntegrable _ _

Conclusion "微分与积分通过原函数的端点差相连接。"

/-- 在导数条件与可积性成立时，定积分等于原函数端点差。 -/
TheoremDoc intervalIntegral.integral_eq_sub_of_hasDerivAt as "intervalIntegral.integral_eq_sub_of_hasDerivAt" in "微分与积分"
NewTheorem intervalIntegral.integral_eq_sub_of_hasDerivAt
