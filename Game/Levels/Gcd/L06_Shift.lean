import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 6
Title "给一个输入加上整倍数"
Introduction "仓库重新分配物资：第二批增加了 k 包，每包恰好有 a 件物品。管理员想知道统一包装的最大规格是否因此改变。\n\n第二个数由 b 变成 b + k * a。由于变化量是第一个数的整倍数，原有的公因数条件不会改变。寻找直接描述这一变换的 gcd 定理。"

Statement (a b k : Nat) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  Hint "注意 a 不变，变化的是第二个参数 b。库定理中的参数顺序很重要。"
  Hint (hidden := true) "`exact Nat.gcd_add_mul_right_right a b k` 使用原来的 b 和倍数 k。"
  exact Nat.gcd_add_mul_right_right a b k

Conclusion "在一个输入上加上另一个输入的整数倍，保持最大公约数。类似的保持结构思想也会出现在矩阵的行变换中。"

/-- 在第二个参数中加上第一个参数的整数倍保留 gcd。 -/
TheoremDoc Nat.gcd_add_mul_right_right as "Nat.gcd_add_mul_right_right" in "自然数与整除"
NewTheorem Nat.gcd_add_mul_right_right
