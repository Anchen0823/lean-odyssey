import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 2
Title "公因数整除和"
Introduction "两批矿石分别能按同一个规格 d 分装。现在要将两批合在一起，证明合并后的数量仍然整除。\n\n先从两条整除假设中取出各自的商，再把商相加，用分配律核验新的乘法等式。"

Statement (d a b : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  Hint "用 `rcases ha with ⟨u, rfl⟩` 和 `rcases hb with ⟨v, rfl⟩` 将两个数量改写成 d 的倍数。"
  Hint (hidden := true) "此时总量是 d * u + d * v。用 u + v 作见证，再以 `ring` 证明等式。"
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  exact ⟨u + v, by ring⟩

Conclusion "合并时公共因子 d 被保留下来。`rcases` 的 `rfl` 模式不仅取出见证，还能按等式直接替换原来的数量。"
