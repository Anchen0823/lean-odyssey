import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 7
Title "右逆推出满射"
Introduction "工程师又给出另一种保证：任何目的编号 y，只要按 g 选出一个输入，再通过 f，就一定能抵达 y。\n\n这叫右逆关系：`f (g y) = y`。要证明 f 满射，只需给任意 y 找到一个这样的输入。"

Statement (f g : Nat → Nat) (h : ∀ y, f (g y) = y) : Function.Surjective f := by
  Hint "先 `intro y`。目标是找一个 x，使 f x = y。假设 h 在 y 处提供了什么等式？"
  Hint (hidden := true) "用 `g y` 作为见证，`h y` 作为等式证明，构造 `⟨g y, h y⟩`。"
  intro y
  exact ⟨g y, h y⟩

Conclusion "右逆为每个输出提供了一个可以到达它的输入，因此 f 是满射。它并不自动说明所有输入都能被唯一恢复。"
