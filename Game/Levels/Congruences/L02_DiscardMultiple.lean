import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 2
Title "去掉模数的整倍数"
Introduction "把分解式中的商和余数分开，说明为什么整倍数可以省略。\n\n相关练习：[同余就是余数相等](../congruences/1)。"

Statement (m k r : ℕ) : m * k + r ≡ r [MOD m] := by
  Hint "按 Nat.ModEq 看余数，或取用 Nat.ModEq.modulus_mul_add。输入 `exact Nat.ModEq.modulus_mul_add`。"
  Hint (hidden := true) "先观察 m 与 k 的位置，库引理以 m * k + r 表示整倍数加余数。"
  exact Nat.ModEq.modulus_mul_add

Conclusion "去掉倍数后，r 仍可能比 m 大；同余式仍然成立。"

/-- 去掉模数的整倍数保持同余。 -/
TheoremDoc Nat.ModEq.modulus_mul_add as "Nat.ModEq.modulus_mul_add" in "同余与模幂"
NewTheorem Nat.ModEq.modulus_mul_add
