import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 4
Title "从和中减去已知倍数"
Introduction "一批货物总量 a + b 与其中已取出的部分 a 都是规格 d 的整数倍。管理员想判断剩余的 b 是否仍是 d 的倍数。\n\n题目使用整数，因此可以自由使用普通减法。先将 b 写成两个已知倍数的差，再调用整除减法定理。"

Statement (d a b : Int) (hs : d ∣ a + b) (ha : d ∣ a) : d ∣ b := by
  Hint "先把目标中的 b 改写成 `(a + b) - a`。可以用 `have` 记录这个等式。"
  Hint (hidden := true) "`have e : b = (a + b) - a := by ring` 后 `rw [e]`；`Int.dvd_sub hs ha` 提供所需整除证明。"
  have e : b = (a + b) - a := by ring
  rw [e]
  exact Int.dvd_sub hs ha

Conclusion "你从总量中剥离了一个已知倍数。相同思路在最大公约数的辗转相除以及整数线性组合中都很常见。"

/-- 若 d 同时整除两个整数，则 d 也整除它们的差。 -/
TheoremDoc Int.dvd_sub as "Int.dvd_sub" in "素因数与整除"
NewTheorem Int.dvd_sub
