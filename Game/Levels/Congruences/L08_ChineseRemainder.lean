import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 8
Title "挑战：从兼容性取出公共解"
Introduction "从中国剩余定理返回的带性质对象中取出一个自然数，满足两个同余式。\n\n可以用 `let t := n + 1` 给对象取局部名字，后文用 t 就表示这个数。若对象自带性质，常用 `.val` 取它的值，用 `.property` 取附带的证明。\n\n最后交出同一个数，它要同时满足两条同余条件。 需要回看相关练习时，可打开[两条余数约束的必要条件](../congruences/7)。"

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
