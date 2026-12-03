import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 3
Title "预先承诺的行动"
Introduction "给定一个固定行动，它对所有观测都有效。构造相应的应答策略，并证明该策略对两种观测的回答相同。\n\n相关练习：[按观测选择不同的见证](../strategygames/2)。"

Statement {Y : Type*} (R : Bool → Y → Prop) (u : Y) (h : ∀ b, R b u) : ∃ g : Bool → Y, (∀ b, R b (g b)) ∧ g false=g true := by
  Hint "预先选择行动意味着应答不依赖观测。"
  Hint (hidden := true) "用常函数保存这份承诺。 输入 `exact ⟨fun _ => u,h,rfl⟩`。"
  exact ⟨fun _ => u,h,rfl⟩

Conclusion "固定行动总可以转化为策略，但会丢掉根据观测调整的自由。"
