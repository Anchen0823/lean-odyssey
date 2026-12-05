import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 2
Title "去掉模数的整倍数"
Introduction "钟表记录了一段长为 m * k + r 的航程。前面的 m * k 恰好是 k 个完整周期，不会改变最终的钟面读数。\n\n这里 r 不一定小于 m。要证明的只是两个数模 m 同余，而不是 r 已经是标准余数。"

Statement (m k r : ℕ) : m * k + r ≡ r [MOD m] := by
  Hint "目标中的 m * k 是模数的整倍数。查找描述这一规律的同余定理。"
  Hint (hidden := true) "`Nat.ModEq.modulus_mul_add` 的结论正好是当前形式，可用 `exact`。"
  exact Nat.ModEq.modulus_mul_add

Conclusion "模数的整倍数可以从同余式中去掉。只有额外满足范围限制时，剩下的代表元才一定是标准余数。"

/-- 去掉模数的整倍数保持同余。 -/
TheoremDoc Nat.ModEq.modulus_mul_add as "Nat.ModEq.modulus_mul_add" in "同余与模幂"
NewTheorem Nat.ModEq.modulus_mul_add
