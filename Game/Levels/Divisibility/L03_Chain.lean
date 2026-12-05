import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 3
Title "串起两个商"
Introduction "矿石先按规格 a 分装成规格 b 的大包，再把若干个 b 合成规格 c 的整批。调度员想知道 c 是否必然也是 a 的倍数。\n\n从 `a ∣ b` 与 `b ∣ c` 分别取出两个整数商，沿乘法等式将 c 表示成 a 的倍数。"

Statement (a b c : Int) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  Hint "拆开两条整除假设，将 b、c 都替换为对应的乘法表达式。"
  Hint (hidden := true) "若两个商是 u、v，则 c = a * u * v。使用 u * v 作见证，并用 `ring` 整理。"
  rcases hab with ⟨u, rfl⟩
  rcases hbc with ⟨v, rfl⟩
  exact ⟨u * v, by ring⟩

Conclusion "整除关系具有传递性。两段整除见证相乘，就构成首尾整除的见证，这背后是乘法结合律。"
