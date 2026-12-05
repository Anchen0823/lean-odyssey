import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 1
Title "同余就是余数相等"
Introduction "在 Lean 中读出模数的位置，把同余记号还原成两个余数的等式。\n\n相关练习：[互素只允许公因数一](../gcd/7)、[后继运算能否作用在余数类上](../relations/7)。"

Statement (m a b : ℕ) : a ≡ b [MOD m] ↔ a % m = b % m := by
  Hint "展开 Nat.ModEq 后，两边是同一个命题。输入 `rfl`。"
  Hint (hidden := true) "可以直接用 rfl。"
  rfl

Conclusion "模数是同余关系的参数，两个代表元无需相等。"

/-- Nat.ModEq m a b 表示 a 与 b 除以 m 的余数相同。 -/
DefinitionDoc Nat.ModEq as "Nat.ModEq" in "自然数与整除"
NewDefinition Nat.ModEq
