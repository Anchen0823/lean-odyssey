import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 2
Title "把一个周期重复任意次"
Introduction "把能得到余数一的指数乘以任意自然次数。\n\n相关练习：[对同余的底数取幂](../modularpowers/1)。"

Statement (a n k q : ℕ) (h : a^k ≡ 1 [MOD n]) : a^(k*q) ≡ 1 [MOD n] := by
  Hint "先把指数乘积改写成迭代乘方。输入 `rw [pow_mul]`。"
  Hint (hidden := true) "对 h 再取 q 次幂。"
  rw [pow_mul]
  Hint (strict := true) "Lean 会化简现有证据和目标，再比较两者；using 后放提供证据的那一项。输入 `simpa using h.pow q`。"
  simpa using h.pow q

Conclusion "周期及其倍数都可以用于移除幂的高位部分。"

/-- 将指数的乘积分解为迭代求幂。 -/
TheoremDoc pow_mul as "pow_mul" in "同余与模幂"

/-- 一的自然数次幂等于一。 -/
TheoremDoc one_pow as "one_pow" in "同余与模幂"
NewTheorem pow_mul one_pow
