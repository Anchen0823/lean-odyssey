import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 2
Title "把一个周期重复任意次"
Introduction "计时钟在进行 k 次乘法后回到余数 1。调度员希望将这一轮重复 q 次，并保证最终仍然回到原来的余数。\n\n指数 k*q 可以理解为先求 a^k，再将结果取 q 次幂。对已知同余式应用上一关的规律。"

Statement (a n k q : ℕ) (h : a^k ≡ 1 [MOD n]) : a^(k*q) ≡ 1 [MOD n] := by
  Hint "用 `rw [pow_mul]` 将指数乘法改写成嵌套乘方。"
  Hint (hidden := true) "`h.pow q` 证明了所需的同余；用 `simpa using h.pow q` 化简右侧。"
  rw [pow_mul]
  simpa using h.pow q

Conclusion "一个返回余数 1 的指数，其任意自然数倍也具有相同性质。这里不要求 k 是最小的正周期。"

/-- 将指数的乘积分解为迭代求幂。 -/
TheoremDoc pow_mul as "pow_mul" in "同余与模幂"

/-- 一的自然数次幂等于一。 -/
TheoremDoc one_pow as "one_pow" in "同余与模幂"
NewTheorem pow_mul one_pow
