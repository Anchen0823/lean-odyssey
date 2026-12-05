import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 6
Title "用欧拉函数给出周期"
Introduction "工程师不再逐个尝试指数寻找周期，而改用欧拉函数 `Nat.totient n`，它统计不超过 n 且与 n 互素的正整数数量。\n\n欧拉定理在 a 与 n 互素时提供一个可用周期。题面的指数由完整的欧拉周期与剩余指数 r 组成。"

Statement (a n q r : ℕ) (ha : Nat.Coprime a n) : a^(Nat.totient n*q+r) ≡ a^r [MOD n] := by
  Hint "先由 `Nat.ModEq.pow_totient ha` 得到一轮同余，再取 q 次幂。"
  Hint (hidden := true) "用 `rw [pow_add, pow_mul]` 展开指数，再将周期的同余两侧乘以 a^r，使用 `simpa`。"
  rw [pow_add, pow_mul]
  simpa using (Nat.ModEq.pow_totient ha).pow q |>.mul_right (a^r)

Conclusion "欧拉函数给出的周期足以进行降指数，即使它不是最小正周期。互素条件是调用欧拉定理的关键。"

/-- 当底数与模数互素时，欧拉函数给出幂的一个周期。 -/
TheoremDoc Nat.ModEq.pow_totient as "Nat.ModEq.pow_totient" in "同余与模幂"

/-- 计数从零到模数以下与它互素的整数。 -/
DefinitionDoc Nat.totient as "Nat.totient" in "自然数与整除"
NewTheorem Nat.ModEq.pow_totient
NewDefinition Nat.totient
