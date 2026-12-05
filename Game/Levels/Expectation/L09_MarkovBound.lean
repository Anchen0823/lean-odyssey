import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 9
Title "挑战：用均值约束尾部概率"
Introduction "调度员只有一个非负收益变量 X 的整体均值，却想估计某类高收益事件 s 出现的概率。已知每个属于 s 的结果都至少获得 t。\n\n这是独立综合挑战。请根据逐点非负性与事件内的收益下界，证明 t * P.mass s ≤ P.mean X。题面没有要求 t 为正，也没有要求 X 独立于事件。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (s : Finset Ω) (t : ℝ) (hX : ∀ x, 0 ≤ X x) (hs : ∀ x ∈ s, t ≤ X x) : t * P.mass s ≤ P.mean X := by
  calc
    t * P.mass s = ∑ i ∈ s, P.weight i * t := by rw [mul_comm, FiniteLaw.mass, Finset.sum_mul]
    _ ≤ ∑ i ∈ s, P.weight i * X i := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (P.nonneg i))
    _ ≤ P.mean X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (P.nonneg i) (hX i))

Conclusion "事件内的加权收益至少为 t 乘以事件概率，而事件外的收益也非负，因此整体期望不会低于这一贡献。当 t > 0 且 s 取为 X ≥ t 的事件时，两边除以 t 就得到马尔可夫不等式。"
