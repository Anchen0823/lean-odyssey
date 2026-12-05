import Game.Levels.Couplings.L05_EventUpperBound
import Game.Levels.Couplings.L04_SwapCoupling
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 7
Title "把单边界合为绝对值界"
Introduction "调度员已经得到 X 相对 Y 的单边误差界，但设备的输出概率也可能朝另一个方向偏离。\n\n交换 X、Y，使用相同的单边定理，再用失配对称性统一两个上界。最后将双向不等式包装成绝对值界。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y := by
  Hint "分别取得 `OdysseyCoupling.upper P X Y s` 与交换 X、Y 的版本。"
  Hint (hidden := true) "用 `OdysseyCoupling.swap` 将反向的失配项改成同一个量，再用 `apply abs_le.mpr`、`constructor` 和 `linarith`。"
  have forward := OdysseyCoupling.upper P X Y s
  have reverse := OdysseyCoupling.upper P Y X s
  rw [OdysseyCoupling.swap P Y X] at reverse
  apply abs_le.mpr
  constructor <;> linarith

Conclusion "共享随机输入下的失配概率控制任意输出事件的概率差。这说明构造合适的耦合，可以用来证明两个分布之间的接近程度。"

/-- 事件概率之差的绝对值不超过失配率。 -/
theorem OdysseyCoupling.absolute {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y :=
  MyGame.Couplings.level7 P X Y s

/-- 事件概率之差的绝对值不超过失配率。 -/
TheoremDoc OdysseyCoupling.absolute as "OdysseyCoupling.absolute" in "有限概率与耦合"
NewTheorem OdysseyCoupling.absolute
