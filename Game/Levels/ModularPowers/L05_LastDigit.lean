import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 5
Title "三的幂的末位"
Introduction "给出所有指数形如 4q+2 的三的幂的十进制末位。"

Statement (q : ℕ) : 3^(4*q+2) ≡ 9 [MOD 10] := by
  Hint "先算出 3 的四次幂的末位。"
  Hint (hidden := true) "把余下的二次幂单独乘在右边。"
  have cycle : (3:ℕ)^4 ≡ 1 [MOD 10] := by decide
  rw [pow_add, pow_mul]
  simpa using (cycle.pow q).mul_right 9

Conclusion "一次小指数计算确定整个无穷子序列的末位。"

/-- 同余式两边可以同乘一个右因子。 -/
TheoremDoc Nat.ModEq.mul_right as "Nat.ModEq.mul_right" in "同余与模幂"
NewTheorem Nat.ModEq.mul_right
