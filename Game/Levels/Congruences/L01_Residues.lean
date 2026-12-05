import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 1
Title "同余就是余数相等"
Introduction "矿洞的计时钟每隔 m 个刻度转回起点。档案员只记录钟上的读数，而不记录已经转了多少圈。\n\n`a ≡ b [MOD m]` 表示 a 与 b 模 m 同余，也就是 `a % m = b % m`。在 Lean 中这正是 `Nat.ModEq` 的定义；不要将同余误读为两个数本身相等。"

Statement (m a b : ℕ) : a ≡ b [MOD m] ↔ a % m = b % m := by
  Hint "展开 Nat.ModEq，比较左右两边的命题。"
  Hint (hidden := true) "两边按定义相同，使用 `rfl`。"
  rfl

Conclusion "同余将自然数按余数分类。模数决定了保留多少信息；同余的两个代表元完全可以不同。"

/-- Nat.ModEq m a b 表示 a 与 b 除以 m 的余数相同。 -/
DefinitionDoc Nat.ModEq as "Nat.ModEq" in "自然数与整除"
NewDefinition Nat.ModEq
