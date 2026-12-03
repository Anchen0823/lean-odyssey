import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 2
Title "按观测选择不同的见证"
Introduction "先读到一个布尔值，再选取满足 R 的应答。把两行存在证据组成一个可调用的策略，且不使用一般选择公理。\n\n相关练习：[检查两种可能应答](../strategygames/1)。"

Statement {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) := by
  Hint "先分别拆出两份存在证据。输入 `obtain ⟨x,hx⟩ := f`。"
  Hint (hidden := true) "按实际观测的布尔值返回对应见证。"
  obtain ⟨x,hx⟩ := f
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨y,hy⟩ := t`。"
  obtain ⟨y,hy⟩ := t
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨fun b => if b then {y} else {x},?_⟩`。"
  refine ⟨fun b => if b then y else x,?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro b`。"
  intro b
  Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases {b} <;> assumption`。"
  cases b <;> assumption

Conclusion "有限的两行证据足以显式构造应答函数。"

/-- 把两个逐行见证组装成依赖于布尔输入的策略。 -/
theorem OdysseyGame.respond {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) :=
  MyGame.StrategyGames.level2 R f t

/-- 把两个逐行见证组装成依赖于布尔输入的策略。 -/
TheoremDoc OdysseyGame.respond as "OdysseyGame.respond" in "路径与策略"
NewTheorem OdysseyGame.respond
