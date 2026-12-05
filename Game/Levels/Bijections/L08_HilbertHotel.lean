import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 8
Title "挑战：给无限旅馆增加一名住客"
Introduction "函数之城的无限旅馆以自然数编号，所有房间都已有住客。这时又来了一位新客，店主希望安排每个人且不让两位客人住进同一间房。\n\n`Option ℕ` 中的 `none` 代表新客，`some n` 代表原来编号 n 的客人。这是独立挑战，题面已指定新房号规则，请构造完整的双向等价。"

Statement : ∃ e : Option ℕ ≃ ℕ, e none=0 ∧ ∀ n, e (some n)=n+1 := by
  let room : Option ℕ → ℕ := fun | none => 0 | some n => n+1
  let guest : ℕ → Option ℕ := fun | 0 => none | n+1 => some n
  refine ⟨⟨room,guest,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro x
    cases x <;> rfl
  · intro n
    cases n <;> rfl

Conclusion "新客住零号房，旧住客全部后移一格。反向根据房号为零或后继恢复住客身份，证明两种往返都不丢失信息。这说明无限集合可以与加入新元素后的集合等势。"

/-- 在原类型上加入一个额外的无值选项。 -/
DefinitionDoc Option as "Option" in "函数与等价"

/-- 可选类型中额外加入的单独元素。 -/
DefinitionDoc Option.none as "Option.none" in "函数与等价"

/-- 将原类型的元素标记为一个可选值。 -/
DefinitionDoc Option.some as "Option.some" in "函数与等价"

/-- 对自然数或可选类型的构造子逐个分情况。 -/
TacticDoc cases
NewDefinition Option Option.none Option.some
NewTactic cases
