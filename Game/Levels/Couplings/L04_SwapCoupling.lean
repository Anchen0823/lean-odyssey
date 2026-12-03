import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 4
Title "交换两个观测"
Introduction "证明同步输入下的失配概率对交换两个输出不敏感。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X := by
  Hint "相等关系是对称的。"
  Hint (hidden := true) "仅须逐个样本交换比较方向。"
  unfold FiniteLaw.mismatch
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : X i=Y i
  · simp [same]
  · simp [same,Ne.symm same]

Conclusion "同一个失配量可以给两个方向上的误差提供预算。"

/-- 交换观测不改变失配概率。 -/
theorem OdysseyCoupling.swap {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X :=
  MyGame.Couplings.level4 P X Y

/-- 交换观测不改变失配概率。 -/
TheoremDoc OdysseyCoupling.swap as "OdysseyCoupling.swap" in "有限概率与耦合"
NewTheorem OdysseyCoupling.swap
