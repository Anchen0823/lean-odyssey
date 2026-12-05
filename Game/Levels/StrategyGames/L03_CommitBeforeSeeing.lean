import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 3
Title "预先承诺的行动"
Introduction "裁判改变规则：玩家必须在看到对手行动之前提交自己的选择 u。如果它确实对所有观测都有效，当然也可以将它包装成一个应答函数。\n\n预先承诺意味着这个函数不能随输入改变。题面要求同时核验应答的正确性及两种观测下的取值相同。"

Statement {Y : Type*} (R : Bool → Y → Prop) (u : Y) (h : ∀ b, R b u) : ∃ g : Bool → Y, (∀ b, R b (g b)) ∧ g false=g true := by
  Hint "用 `fun _ => u` 构造不依赖观测的函数，再利用 h。"
  Hint (hidden := true) "`exact ⟨fun _ => u,h,rfl⟩`。"
  exact ⟨fun _ => u,h,rfl⟩

Conclusion "固定行动是常函数策略的特例。允许观察后再应答则具有更大的选择空间，下一关将展示这种额外自由为何重要。"
