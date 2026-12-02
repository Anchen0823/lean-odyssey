import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 1
Title "对同余的底数取幂"
Introduction "保留模数和指数，同时替换幂运算的底数。"

Statement (n a b j : ℕ) (h : a ≡ b [MOD n]) : a^j ≡ b^j [MOD n] := by
  Hint "乘法保持同余，幂是重复乘法。"
  Hint (hidden := true) "用 h.pow j。"
  exact h.pow j

Conclusion "指数为零时两个值都为一。"
