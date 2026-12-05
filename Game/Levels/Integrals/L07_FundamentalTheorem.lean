import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 7
Title "由原函数计算定积分"
Introduction "测量师知道 F 的导数在每个点都等于 f，希望用 F 的端点值计算 f 的累积量。\n\n这是微积分基本定理的一个形式。hF 为各点提供导数证书，而 hf 保证被积函数连续，从而在有限区间可积。应用定理时需要分别交出这些数学依据。"

Statement (F f : ℝ → ℝ) (a b : ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) : (∫ x in a..b, f x) = F b-F a := by
  Hint "使用 `apply intervalIntegral.integral_eq_sub_of_hasDerivAt`，观察产生的导数和可积性子目标。"
  Hint (hidden := true) "导数子目标引入 x 与其区间条件，再用 `hF x`；可积性子目标用 `hf.intervalIntegrable _ _`。"
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact hF x
  · exact hf.intervalIntegrable _ _

Conclusion "积分将变化率累积成原函数的净变化 F b-F a。证明中只使用区间内的导数信息，题面给出的全局导数证书比实际需要更强。"

/-- 在导数条件与可积性成立时，定积分等于原函数端点差。 -/
TheoremDoc intervalIntegral.integral_eq_sub_of_hasDerivAt as "intervalIntegral.integral_eq_sub_of_hasDerivAt" in "微分与积分"
NewTheorem intervalIntegral.integral_eq_sub_of_hasDerivAt
