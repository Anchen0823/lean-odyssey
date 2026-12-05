import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 5
Title "三的幂的末位"
Introduction "计时站要为档案中的 3 的高次幂标注十进制末位。直接计算所有幂太慢，工程师先观察较短的循环。\n\n模 10 的余数就是十进制末位。题面指数形如 4*q+2，先检查 3 的四次幂能否构成周期，再处理余下的二次幂。"

Statement (q : ℕ) : 3^(4*q+2) ≡ 9 [MOD 10] := by
  Hint "用 `decide` 证明 ` (3:ℕ)^4 ≡ 1 [MOD 10]`，将结果命名为 cycle。"
  Hint (hidden := true) "`rw [pow_add, pow_mul]` 后用 `simpa using (cycle.pow q).mul_right 9`。"
  have cycle : (3:ℕ)^4 ≡ 1 [MOD 10] := by decide
  rw [pow_add, pow_mul]
  simpa using (cycle.pow q).mul_right 9

Conclusion "3⁴ 模 10 为 1，而 3² 的末位为 9。因此不论 q 有多大，所有指定指数的末位都相同。"

/-- 同余式两边可以同乘一个右因子。 -/
TheoremDoc Nat.ModEq.mul_right as "Nat.ModEq.mul_right" in "同余与模幂"
NewTheorem Nat.ModEq.mul_right
