import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 8
Title "挑战：从兼容性取出公共解"
Introduction "从中国剩余定理返回的带性质对象中取出一个自然数，满足两个同余式。"

Statement (m n a b : ℕ) (ok : a ≡ b [MOD m.gcd n]) : ∃ x, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  let witness := Nat.chineseRemainder' ok
  exact ⟨witness.val, witness.property⟩

Conclusion "公共模数上的一致性既是必要条件，也能构造公共解。"

/-- 根据最大公约数上的相容性，构造同时满足两条余数约束的自然数。 -/
DefinitionDoc Nat.chineseRemainder' as "Nat.chineseRemainder'" in "自然数与整除"
NewDefinition Nat.chineseRemainder'

/-- let 为当前证明中的一个表达式指定本地名字。 -/
TacticDoc «let»
NewTactic «let»
