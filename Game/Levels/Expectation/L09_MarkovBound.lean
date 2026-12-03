import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 9
Title "挑战：用均值约束尾部概率"
Introduction "随机变量处处非负，并且在事件 s 上至少为 t。证明 t 乘以该事件概率至多等于总体均值。\n\n收益在事件内有给定下界，在事件外只有非负性。最终比较的是整体均值。 需要回看相关练习时，可打开[方差的符号](../expectation/7)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (s : Finset Ω) (t : ℝ) (hX : ∀ x, 0 ≤ X x) (hs : ∀ x ∈ s, t ≤ X x) : t * P.mass s ≤ P.mean X := by
  calc
    t * P.mass s = ∑ i ∈ s, P.weight i * t := by rw [mul_comm, FiniteLaw.mass, Finset.sum_mul]
    _ ≤ ∑ i ∈ s, P.weight i * X i := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (P.nonneg i))
    _ ≤ P.mean X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (P.nonneg i) (hX i))

Conclusion "取 s 为超过正阈值的样本并除以该阈值，就得到马尔可夫不等式。"
