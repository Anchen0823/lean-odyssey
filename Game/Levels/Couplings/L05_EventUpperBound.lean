import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 5
Title "单边事件误差"
Introduction "证明 X 进入 s 的概率至多为 Y 进入 s 的概率加两者的失配概率。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y := by
  Hint "在每个样本上比较三个贡献。"
  Hint (hidden := true) "两者一致时左侧贡献可由右侧同一事件支付，失配时再由失配预算支付。"
  unfold FiniteLaw.observe FiniteLaw.mismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : X i=Y i
  · simp [e]
  · by_cases a : X i ∈ s <;> by_cases b : Y i ∈ s <;> simp [a,b,e,P.nonneg i]

Conclusion "这是从共享随机输入推导边缘事件误差的单边步骤。"

/-- 任意事件的单向概率差由失配概率控制。 -/
theorem OdysseyCoupling.upper {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y :=
  MyGame.Couplings.level5 P X Y s

/-- 任意事件的单向概率差由失配概率控制。 -/
TheoremDoc OdysseyCoupling.upper as "OdysseyCoupling.upper" in "有限概率与耦合"
NewTheorem OdysseyCoupling.upper
