import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 2
Title "忽略零权重样本"
Introduction "两个观测在每个非零权重样本上相同。证明对任意输出事件，两份观测概率都相同。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (h : ∀ i, P.weight i ≠ 0 → X i=Y i) (s : Finset α) : P.observe X s=P.observe Y s := by
  Hint "对每一项比较它对事件概率的贡献。"
  Hint (hidden := true) "权重为零使两种可能贡献都为零。"
  apply Finset.sum_congr rfl
  intro i _
  by_cases zero : P.weight i=0
  · simp [zero]
  · rw [h i zero]

Conclusion "等概率观测无需在零权重样本上逐点相同。"
