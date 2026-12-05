import Game.Levels.Couplings.L05_EventUpperBound
import Game.Levels.Couplings.L04_SwapCoupling
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 7
Title "把单边界合为绝对值界"
Introduction "为任意输出事件证明两个观测概率之差的绝对值受失配概率控制。\n\n相关练习：[串联两次近似](../couplings/6)。"

Statement {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y := by
  Hint "先交换 X 和 Y，取得反方向的单边界。输入 `have forward := OdysseyCoupling.upper P X Y s`。"
  Hint (hidden := true) "失配概率的对称性将两个预算统一。"
  have forward := OdysseyCoupling.upper P X Y s
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have reverse := OdysseyCoupling.upper P Y X s`。"
  have reverse := OdysseyCoupling.upper P Y X s
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [OdysseyCoupling.swap P Y X] at {reverse}`。"
  rw [OdysseyCoupling.swap P Y X] at reverse
  Hint (strict := true) "用规则的结论对准当前目标，Lean 会显示为使用这条规则还需要证明的前提。输入 `apply abs_le.mpr`。"
  apply abs_le.mpr
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor <;> linarith`。"
  constructor <;> linarith

Conclusion "对所有事件都成立的误差界使耦合能控制分布差异。"

/-- 事件概率之差的绝对值不超过失配率。 -/
theorem OdysseyCoupling.absolute {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y :=
  MyGame.Couplings.level7 P X Y s

/-- 事件概率之差的绝对值不超过失配率。 -/
TheoremDoc OdysseyCoupling.absolute as "OdysseyCoupling.absolute" in "有限概率与耦合"
NewTheorem OdysseyCoupling.absolute
