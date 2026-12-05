import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 4
Title "只能在观测之后获胜"
Introduction "竞技场给出一条简单规则：玩家的应答必须与对手刚刚展示的布尔值相同。允许观察后行动时很容易成功，但要求提前作出固定选择时，情况完全不同。\n\n题面要求同时构造一个保证成功的应答函数，以及否定存在一个对两种观测都成功的固定布尔值。"

Statement : (∃ g : Bool → Bool, ∀ b, g b=b) ∧ ¬ ∃ y : Bool, ∀ b, y=b := by
  Hint "第一支选择一个将 b 原样返回的函数。第二支取出假定的统一见证 y。"
  Hint (hidden := true) "将关于所有 b 的等式分别用于 false、true，再用等式传递与 `Bool.false_ne_true` 得到矛盾。"
  constructor
  · exact ⟨fun b => b,fun _ => rfl⟩
  · rintro ⟨y,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))

Conclusion "先观察再应答时，恒等函数就是获胜策略。提前选择时，同一个 y 却要同时等于 false 和 true，不可能实现。量词顺序在这里直接决定了玩家能获得的信息。"
