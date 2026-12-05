import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 4
Title "拆成两个相邻区间"
Introduction "航线从 a 经中转点 b 到达 c，调度员分别保存了两段积分，希望证明可以将它们合并为整个航程的积分。\n\n题面假设 f 连续，因此能为两段区间分别构造 `IntervalIntegrable` 证书。相邻区间的积分可加性需要这些证书，不要忽略它们。"

Statement (f : ℝ → ℝ) (a b c : ℝ) (hf : Continuous f) : (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x := by
  Hint "`hf.intervalIntegrable` 能对任意两个端点给出区间可积性。分别为 a 到 b、b 到 c 提供证书。"
  Hint (hidden := true) "使用 `intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)`，让 Lean 推断端点。"
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

Conclusion "只要两段积分具有所需的可积性，便可在中转点拼接。这为分段处理复杂积分提供了数学保证。"

/-- 沿相邻区间的积分相加得到全段积分。 -/
TheoremDoc intervalIntegral.integral_add_adjacent_intervals as "intervalIntegral.integral_add_adjacent_intervals" in "微分与积分"

/-- 实连续函数在有向区间上可积。 -/
TheoremDoc Continuous.intervalIntegrable as "Continuous.intervalIntegrable" in "微分与积分"
NewTheorem intervalIntegral.integral_add_adjacent_intervals Continuous.intervalIntegrable
