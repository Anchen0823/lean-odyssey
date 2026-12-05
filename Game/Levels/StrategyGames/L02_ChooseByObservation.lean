import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 2
Title "按观测选择不同的见证"
Introduction "这一轮允许玩家先看见对手的布尔行动，再选择自己的应答。裁判已经为 false 和 true 各提供一份可行应答的存在证明。\n\n任务不是只交出两个孤立的见证，而是构造一个实际可以调用的函数 `strategy : Bool → Y`。它应根据观察结果返回相应见证。"

Statement {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) := by
  Hint "用 `obtain` 分别从 f、t 中取出两种应答与对应性质。"
  Hint (hidden := true) "构造 `fun b => if b then y else x`，再对任意 b 分类并验证该分支的性质。"
  obtain ⟨x,hx⟩ := f
  obtain ⟨y,hy⟩ := t
  refine ⟨fun b => if b then y else x,?_⟩
  intro b
  cases b <;> assumption

Conclusion "在有限的两种输入上，可以逐一提取见证并组成显式策略。这次构造不需要额外调用一般选择公理。"

/-- 把两个逐行见证组装成依赖于布尔输入的策略。 -/
theorem OdysseyGame.respond {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) :=
  MyGame.StrategyGames.level2 R f t

/-- 把两个逐行见证组装成依赖于布尔输入的策略。 -/
TheoremDoc OdysseyGame.respond as "OdysseyGame.respond" in "路径与策略"
NewTheorem OdysseyGame.respond
