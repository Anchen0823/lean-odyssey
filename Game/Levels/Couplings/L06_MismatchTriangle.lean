import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 6
Title "串联两次近似"
Introduction "共享一个样本的三个观测 X、Y、Z 中，证明首尾的失配概率不超过相邻两次失配概率之和。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y Z : Ω → α) : P.mismatch X Z ≤ P.mismatch X Y + P.mismatch Y Z := by
  Hint "若首尾不同，至少有一段输出不同。"
  Hint (hidden := true) "不必假设相邻两段的失配事件彼此独立。"
  unfold FiniteLaw.mismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : X i=Y i <;> by_cases b : Y i=Z i <;> by_cases c : X i=Z i <;> simp_all [P.nonneg i]

Conclusion "串联的近似误差可以用这一上界累计。"
