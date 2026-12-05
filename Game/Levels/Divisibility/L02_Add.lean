import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 2
Title "公因数整除和"
Introduction "把两个整数商相加，构造总和的商。\n\n相关练习：[商就是见证](../divisibility/1)。"

Statement (d a b : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  Hint "把 ha 和 hb 分别拆成一个商和对应等式。输入 `rcases ha with ⟨u, rfl⟩`。"
  Hint (hidden := true) "两个见证 u、v 合并为 u+v，用乘法分配律验证。"
  rcases ha with ⟨u, rfl⟩
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases hb with ⟨v, rfl⟩`。"
  rcases hb with ⟨v, rfl⟩
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{u} + {v}, by ring⟩`。"
  exact ⟨u + v, by ring⟩

Conclusion "分配律解释了公因数为什么能从和中提出。"
