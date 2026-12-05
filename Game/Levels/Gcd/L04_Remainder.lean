import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 4
Title "取余的一步保留 gcd"
Introduction "直接列出大整数的全部因数十分费力，矿洞改用欧几里得算法。每一步把 (a, b) 替换为 (b % a, a)，而最大公约数不变。\n\n这里 `%` 表示余数。检查库定理 `Nat.gcd_rec` 的等式方向，再与当前目标比较。"

Statement (a b : Nat) : Nat.gcd (b % a) a = Nat.gcd a b := by
  Hint "`Nat.gcd_rec a b` 左边是原来的 gcd，右边是替换后的 gcd。目标的左右两侧顺序相同吗？"
  Hint (hidden := true) "用 `Eq.symm` 将 `Nat.gcd_rec a b` 的等式反向。"
  exact Eq.symm (Nat.gcd_rec a b)

Conclusion "一次取余不会改变 gcd。当 a > 0 时，b % a 严格小于 a，因而反复执行可以逐步缩小问题。"

/-- 以 b % a 和 a 替换 a 和 b，最大公约数保持。 -/
TheoremDoc Nat.gcd_rec as "Nat.gcd_rec" in "自然数与整除"
NewTheorem Nat.gcd_rec
