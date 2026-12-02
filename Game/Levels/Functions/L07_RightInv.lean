import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 7
Title "右逆推出满射"
Introduction "为每个 y 写出一个明确的原像。"

Statement (f g : Nat → Nat) (h : ∀ y, f (g y) = y) : Function.Surjective f := by
  Hint "如果先对 y 应用 g，再应用 f，假设给出了什么？"
  Hint (hidden := true) "使用见证 g y，剩下的等式由 h y 提供。"
  intro y
  exact ⟨g y, h y⟩

Conclusion "右逆是一个帮我们选择原像的函数。"
