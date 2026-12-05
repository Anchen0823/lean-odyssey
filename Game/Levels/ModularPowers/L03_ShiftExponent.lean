import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 3
Title "将指数平移一个周期"
Introduction "在任意指数上增加一个已知周期，证明余数保持相同。\n\n相关练习：[把一个周期重复任意次](../modularpowers/2)。"

Statement (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^(r+k) ≡ a^r [MOD n] := by
  Hint "指数加法对应乘法。输入 `rw [pow_add]`。"
  Hint (hidden := true) "将 h 的两边乘以 a^r。"
  rw [pow_add]
  Hint (strict := true) "这一步可用 `Nat.ModEq.refl`。自然数与自身同余。输入 `simpa using (Nat.ModEq.refl (a^r)).mul h`。"
  simpa using (Nat.ModEq.refl (a^r)).mul h

Conclusion "相邻的周期块给出相同的余数。"

/-- 把两个指数的和展开为幂的乘积。 -/
TheoremDoc pow_add as "pow_add" in "同余与模幂"
NewTheorem pow_add
