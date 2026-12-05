import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 6
Title "串联两次近似"
Introduction "模拟器的输出要经过两次近似处理，分别得到 Y 与 Z。调度员希望估计原始观测 X 与最终观测 Z 的失配概率。\n\n在同一个随机样本上，若 X 与 Z 不同，那么 X 与 Y、Y 与 Z 至少有一对不同。逐项使用这一逻辑关系，再将权重加起来。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y Z : Ω → α) : P.mismatch X Z ≤ P.mismatch X Y + P.mismatch Y Z := by
  Hint "展开 mismatch，将右边两个和合并，逐样本比较三个指示贡献。"
  Hint (hidden := true) "分别对三组输出等式作 `by_cases`，利用相等的传递性和 `simp_all [P.nonneg i]`。"
  unfold FiniteLaw.mismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : X i=Y i <;> by_cases b : Y i=Z i <;> by_cases c : X i=Z i <;> simp_all [P.nonneg i]

Conclusion "失配概率满足三角型不等式。累积两次近似的误差上界时，不需要假设两次失配彼此独立。"
