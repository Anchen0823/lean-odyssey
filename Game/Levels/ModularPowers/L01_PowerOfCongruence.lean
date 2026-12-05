import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 1
Title "对同余的底数取幂"
Introduction "计时装置只能存储底数的余数，却需要反复计算它的幂。工程师想确定，先将底数替换成同余的代表元是否安全。\n\n同余保持乘法，幂则是重复乘法。只要底数同余，使用同一个自然数指数就能得到同余的结果。"

Statement (n a b j : ℕ) (h : a ≡ b [MOD n]) : a^j ≡ b^j [MOD n] := by
  Hint "现有 h 是底数的同余证据，寻找它关于自然数幂的保持性质。"
  Hint (hidden := true) "`exact h.pow j`。"
  exact h.pow j

Conclusion "底数可以先化为较小的代表元再取幂；指数为 0 时也成立，因为两边都为 1。"
