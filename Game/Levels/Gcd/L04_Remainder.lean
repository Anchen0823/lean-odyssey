import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 4
Title "取余的一步保留 gcd"
Introduction "阅读欧几里得递推，按正确顺序选择除数和余数。\n\n相关练习：[怎样证明候选数就是 gcd](../gcd/3)。"

Statement (a b : Nat) : Nat.gcd (b % a) a = Nat.gcd a b := by
  Hint "Nat.gcd_rec 的右侧用 b 除以 a 的余数替换原来的 b。"
  Hint (hidden := true) "目标的方向与 Nat.gcd_rec 相反。 输入 `exact Eq.symm (Nat.gcd_rec a b)`。"
  exact Eq.symm (Nat.gcd_rec a b)

Conclusion "当 a 大于零时，新的首参数比 a 小，这给出递推下降的依据。"

/-- 以 b % a 和 a 替换 a 和 b，最大公约数保持。 -/
TheoremDoc Nat.gcd_rec as "Nat.gcd_rec" in "自然数与整除"
NewTheorem Nat.gcd_rec
