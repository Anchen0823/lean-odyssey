import Game.Levels.Couplings.L05_EventUpperBound
import Game.Levels.Couplings.L04_SwapCoupling
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 7
Title "把单边界合为绝对值界"
Introduction "为任意输出事件证明两个观测概率之差的绝对值受失配概率控制。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y := by
  Hint "先交换 X 和 Y，取得反方向的单边界。"
  Hint (hidden := true) "失配概率的对称性将两个预算统一。"
  have forward := OdysseyCoupling.upper P X Y s
  have reverse := OdysseyCoupling.upper P Y X s
  rw [OdysseyCoupling.swap P Y X] at reverse
  apply abs_le.mpr
  constructor <;> linarith

Conclusion "对所有事件都成立的误差界使耦合能控制分布差异。"

/-- 事件概率之差的绝对值不超过失配率。 -/
theorem OdysseyCoupling.absolute {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y :=
  MyGame.Couplings.level7 P X Y s

/-- 事件概率之差的绝对值不超过失配率。 -/
TheoremDoc OdysseyCoupling.absolute as "OdysseyCoupling.absolute" in "有限概率与耦合"
NewTheorem OdysseyCoupling.absolute
