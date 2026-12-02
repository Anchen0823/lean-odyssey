import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 4
Title "只能在观测之后获胜"
Introduction "应答必须等于刚看到的布尔值。构造总能成功的策略，同时证明不存在一个提前固定的应答对所有观测成功。"

Statement : (∃ g : Bool → Bool, ∀ b, g b=b) ∧ ¬ ∃ y : Bool, ∀ b, y=b := by
  Hint "考虑直接原样回答观测。"
  Hint (hidden := true) "若应答固定，分别检查它等于假和等于真。"
  constructor
  · exact ⟨fun b => b,fun _ => rfl⟩
  · rintro ⟨y,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))

Conclusion "观测顺序改变了谁可以依赖谁；这里的差异由两个布尔输入直接证实。"
