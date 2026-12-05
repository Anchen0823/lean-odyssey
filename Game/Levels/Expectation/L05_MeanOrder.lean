import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 5
Title "逐点优势与平均优势"
Introduction "调度员比较两种运输方案 X、Y，已知对每一种可能的天气，X 的收益都不高于 Y。他想确认平均收益也遵循这一顺序。\n\n将期望展开成有限加权和。每个权重都非负，因此将逐点不等式乘上权重后，不等号方向保持不变。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) (h : ∀ x, X x ≤ Y x) : P.mean X ≤ P.mean Y := by
  Hint "用 `Finset.sum_le_sum` 将总和的比较拆成逐项比较；每项需要将 h i 乘上 P.weight i。"
  Hint (hidden := true) "`mul_le_mul_of_nonneg_left (h i) (P.nonneg i)` 给出所需的逐项不等式。"
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i))

Conclusion "逐点优势能够传递到平均优势。这里非负权重是关键；它与证明期望的加法、数乘等式时所依赖的条件并不相同。"

/-- 逐项不等式可以在同一有限集上求和。 -/
TheoremDoc Finset.sum_le_sum as "Finset.sum_le_sum" in "期望与协方差"
NewTheorem Finset.sum_le_sum
