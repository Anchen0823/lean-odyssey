import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 2
Title "按观测选择不同的见证"
Introduction "先读到一个布尔值，再选取满足 R 的应答。把两行存在证据组成一个可调用的策略，且不使用一般选择公理。"

Statement {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) := by
  Hint "先分别拆出两份存在证据。"
  Hint (hidden := true) "按实际观测的布尔值返回对应见证。"
  obtain ⟨x,hx⟩ := f
  obtain ⟨y,hy⟩ := t
  refine ⟨fun b => if b then y else x,?_⟩
  intro b
  cases b <;> assumption

Conclusion "有限的两行证据足以显式构造应答函数。"

/-- 把两个逐行见证组装成依赖于布尔输入的策略。 -/
theorem OdysseyGame.respond {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) :=
  MyGame.StrategyGames.level2 R f t

/-- 把两个逐行见证组装成依赖于布尔输入的策略。 -/
TheoremDoc OdysseyGame.respond as "OdysseyGame.respond" in "路径与策略"
NewTheorem OdysseyGame.respond
