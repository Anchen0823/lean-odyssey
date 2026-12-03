import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 6
Title "左逆推出单射"
Introduction "利用左逆把等像的两个输入恢复出来。"

Statement (f g : Nat → Nat) (h : ∀ x, g (f x) = x) : Function.Injective f := by
  Hint "对输出等式两边都施加 g，再用左逆化简。"
  Hint (hidden := true) "从 x = g (f x) 出发，经由 g (f y) 到 y。"
  intro x y he
  exact Eq.trans (Eq.symm (h x)) (Eq.trans (congrArg g he) (h y))

Conclusion "左逆让每个输入都可以通过其输出恢复。"

/-- 将等式方向翻转。 -/
TheoremDoc Eq.symm as "Eq.symm" in "逻辑与等式"
NewTheorem Eq.symm
