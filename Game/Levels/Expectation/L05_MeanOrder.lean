import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 5
Title "逐点优势与平均优势"
Introduction "两项收益逐点有序，证明非负权重的平均值也有序。\n\n相关练习：[用统一倍率计价](../expectation/4)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) (h : ∀ x, X x ≤ Y x) : P.mean X ≤ P.mean Y := by
  Hint "权重位于不等号两边的左侧。"
  Hint (hidden := true) "用 Finset.sum_le_sum 把平均值比较化为每项比较。 输入 `exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i))`。"
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i))

Conclusion "非负权重保证求平均时保留次序。"

/-- 逐项不等式可以在同一有限集上求和。 -/
TheoremDoc Finset.sum_le_sum as "Finset.sum_le_sum" in "期望与协方差"
NewTheorem Finset.sum_le_sum
