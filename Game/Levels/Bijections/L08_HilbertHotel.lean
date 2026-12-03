import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 8
Title "挑战：给无限旅馆增加一名住客"
Introduction "构造新增一个元素后的自然数类型与自然数之间的双射，新元素住零号，旧住客依次后移。\n\n若 `v : Option ℕ`，输入 `cases v` 会分别处理空值 none 和带一个自然数的 some。每个分支只需要处理一种形状。\n\n所构造的对应须覆盖零号房和所有其余房间，并能从房号找回住客。 需要回看相关练习时，可打开[单射给出与值域的等价](../bijections/7)。"

Statement : ∃ e : Option ℕ ≃ ℕ, e none=0 ∧ ∀ n, e (some n)=n+1 := by
  let room : Option ℕ → ℕ := fun | none => 0 | some n => n+1
  let guest : ℕ → Option ℕ := fun | 0 => none | n+1 => some n
  refine ⟨⟨room,guest,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro x
    cases x <;> rfl
  · intro n
    cases n <;> rfl

Conclusion "零号与后继编号让逆映射能够唯一决定是哪一位住客。"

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
