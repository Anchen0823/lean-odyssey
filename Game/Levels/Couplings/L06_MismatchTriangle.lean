import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 6
Title "串联两次近似"
Introduction "共享一个样本的三个观测 X、Y、Z 中，证明首尾的失配概率不超过相邻两次失配概率之和。\n\n相关练习：[单边事件误差](../couplings/5)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y Z : Ω → α) : P.mismatch X Z ≤ P.mismatch X Y + P.mismatch Y Z := by
  Hint "若首尾不同，至少有一段输出不同。输入 `unfold FiniteLaw.mismatch`。"
  Hint (hidden := true) "不必假设相邻两段的失配事件彼此独立。"
  unfold FiniteLaw.mismatch
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← Finset.sum_add_distrib]`。"
  rw [← Finset.sum_add_distrib]
  Hint (strict := true) "这一步可用 `Finset.sum_le_sum`。逐项不等式可以在同一有限集上求和。输入 `apply Finset.sum_le_sum`。"
  apply Finset.sum_le_sum
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro i _`。"
  intro i _
  Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。"
  Hint (strict := true) (hidden := true) "输入 `by_cases a : X {i}=Y {i} <;> by_cases b : Y {i}=Z {i} <;> by_cases c : X {i}=Z {i} <;> simp_all [P.nonneg {i}]`。"
  by_cases a : X i=Y i <;> by_cases b : Y i=Z i <;> by_cases c : X i=Z i <;> simp_all [P.nonneg i]

Conclusion "串联的近似误差可以用这一上界累计。"
