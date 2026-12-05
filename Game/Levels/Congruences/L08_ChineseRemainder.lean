import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 8
Title "挑战：从兼容性取出公共解"
Introduction "两座钟的记录已经通过相容性检查。调度员现在希望得到一个真正符合两条记录的时刻，而不只是知道它们没有矛盾。\n\n这是独立挑战。给定题面的相容条件 ok，构造一个自然数 x，同时满足两条同余约束。"

Statement (m n a b : ℕ) (ok : a ≡ b [MOD m.gcd n]) : ∃ x, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  let witness := Nat.chineseRemainder' ok
  exact ⟨witness.val, witness.property⟩

Conclusion "`Nat.chineseRemainder' ok` 返回一个带性质的对象：`.val` 是候选自然数，`.property` 证明它同时满足两条约束。相容性不仅必要，而且足以构造公共解。"

/-- 根据最大公约数上的相容性，构造同时满足两条余数约束的自然数。 -/
DefinitionDoc Nat.chineseRemainder' as "Nat.chineseRemainder'" in "自然数与整除"
NewDefinition Nat.chineseRemainder'

/-- let 为当前证明中的一个表达式指定本地名字。 -/
TacticDoc «let»
NewTactic «let»
