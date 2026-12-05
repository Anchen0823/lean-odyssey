import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 6
Title "用欧拉函数给出周期"
Introduction "输入底数与模数互素，用欧拉定理在任意剩余指数前加上整周期。\n\n相关练习：[三的幂的末位](../modularpowers/5)。"

Statement (a n q r : ℕ) (ha : Nat.Coprime a n) : a^(Nat.totient n*q+r) ≡ a^r [MOD n] := by
  Hint "欧拉函数提供一个可用的周期。输入 `rw [pow_add, pow_mul]`。"
  Hint (hidden := true) "从 Nat.ModEq.pow_totient ha 取得一轮同余。"
  rw [pow_add, pow_mul]
  Hint (strict := true) "这一步可用 `Nat.ModEq.pow_totient`。当底数与模数互素时，欧拉函数给出幂的一个周期。输入 `simpa using (Nat.ModEq.pow_totient ha).pow q |>.mul_right (a^r)`。"
  simpa using (Nat.ModEq.pow_totient ha).pow q |>.mul_right (a^r)

Conclusion "这个周期可以使用，即使它未必是最小周期。"

/-- 当底数与模数互素时，欧拉函数给出幂的一个周期。 -/
TheoremDoc Nat.ModEq.pow_totient as "Nat.ModEq.pow_totient" in "同余与模幂"

/-- 计数从零到模数以下与它互素的整数。 -/
DefinitionDoc Nat.totient as "Nat.totient" in "自然数与整除"
NewTheorem Nat.ModEq.pow_totient
NewDefinition Nat.totient
