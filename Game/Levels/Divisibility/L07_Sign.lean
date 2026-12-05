import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 7
Title "相反数带来的反例"
Introduction "档案员把上一关的规则直接抄到了整数账目上。林舟提醒他：正的数量 a 与负的数量 -a 虽然不同，但它们可以互相整除。\n\n目标包含三项：a 整除 -a，-a 整除 a，以及 a ≠ -a。利用整数商可以为负这一特点，构造一个通用的反例。"

Statement (a : Int) (h : 0 < a) : (a ∣ -a) ∧ ((-a) ∣ a) ∧ a ≠ -a := by
  Hint "把合取逐层拆开。两个整除目标都需要一个整数商；最后利用 h : 0 < a 排除相等。"
  Hint (hidden := true) "两个商都可选 -1，并用 `ring` 验证。最后一个目标可交给 `omega` 处理。"
  constructor
  · exact ⟨-1, by ring⟩
  · constructor
    · exact ⟨-1, by ring⟩
    · omega

Conclusion "正整数与它的相反数互相整除，却不相等。因此自然数中的反对称性不能原样搬到整数；这里的区别来自可逆因子 -1。"
