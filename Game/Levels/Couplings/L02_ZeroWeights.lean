import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 2
Title "忽略零权重样本"
Introduction "两台模拟器可能在部分样本上输出不同，但档案员发现这些样本的概率权重都为零。他想判断输出事件的概率是否仍然一致。\n\n对每个样本比较两种观测的贡献。零权重使贡献消失；非零权重则由题面的观测相等条件处理。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (h : ∀ i, P.weight i ≠ 0 → X i=Y i) (s : Finset α) : P.observe X s=P.observe Y s := by
  Hint "用 `apply Finset.sum_congr rfl` 将两个观测概率的等式化为逐项相等。"
  Hint (hidden := true) "按 `P.weight i=0` 分类。零权重分支用 simp；非零分支使用 `rw [h i zero]`。"
  apply Finset.sum_congr rfl
  intro i _
  by_cases zero : P.weight i=0
  · simp [zero]
  · rw [h i zero]

Conclusion "两个观测无需处处相等，只要在所有具有正权重的样本上相等，就能得到相同的输出事件概率。"
