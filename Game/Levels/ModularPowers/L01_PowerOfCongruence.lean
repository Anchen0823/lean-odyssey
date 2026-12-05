import Game.Metadata
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 1
Title "对同余的底数取幂"
Introduction "保留模数和指数，同时替换幂运算的底数。\n\n相关练习：[两条余数约束的必要条件](../congruences/7)、[比较两份候选分解](../primefactors/7)。"

Statement (n a b j : ℕ) (h : a ≡ b [MOD n]) : a^j ≡ b^j [MOD n] := by
  Hint "乘法保持同余，幂是重复乘法。输入 `exact h.pow j`。"
  Hint (hidden := true) "用 h.pow j。"
  exact h.pow j

Conclusion "指数为零时两个值都为一。"
