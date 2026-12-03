import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 3
Title "串起两个商"
Introduction "从两个相继的整除关系得到首尾的整除关系。\n\n相关练习：[公因数整除和](../divisibility/2)。"

Statement (a b c : Int) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  Hint "两个商相乘，能得到 c 相对于 a 的商。输入 `rcases hab with ⟨u, rfl⟩`。"
  Hint (hidden := true) "从 b=a*u、c=b*v 得到 c=a*(u*v)。"
  rcases hab with ⟨u, rfl⟩
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases hbc with ⟨v, rfl⟩`。"
  rcases hbc with ⟨v, rfl⟩
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{u} * {v}, by ring⟩`。"
  exact ⟨u * v, by ring⟩

Conclusion "整除的传递性来自乘法结合律。"
