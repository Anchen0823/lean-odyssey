import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 2
Title "公因数整除和"
Introduction "把两个整数商相加，构造总和的商。"

Statement (d a b : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  Hint "把 ha 和 hb 分别拆成一个商和对应等式。"
  Hint (hidden := true) "两个见证 u、v 合并为 u+v，用乘法分配律验证。"
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  exact ⟨u + v, by ring⟩

Conclusion "分配律解释了公因数为什么能从和中提出。"
