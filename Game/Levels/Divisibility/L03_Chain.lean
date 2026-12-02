import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 3
Title "串起两个商"
Introduction "从两个相继的整除关系得到首尾的整除关系。"

Statement (a b c : Int) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  Hint "两个商相乘，能得到 c 相对于 a 的商。"
  Hint (hidden := true) "从 b=a*u、c=b*v 得到 c=a*(u*v)。"
  rcases hab with ⟨u, rfl⟩
  rcases hbc with ⟨v, rfl⟩
  exact ⟨u * v, by ring⟩

Conclusion "整除的传递性来自乘法结合律。"
