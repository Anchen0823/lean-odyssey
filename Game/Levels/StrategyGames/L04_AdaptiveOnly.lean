import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 4
Title "只能在观测之后获胜"
Introduction "应答必须等于刚看到的布尔值。构造总能成功的策略，同时证明不存在一个提前固定的应答对所有观测成功。\n\n相关练习：[预先承诺的行动](../strategygames/3)。"

Statement : (∃ g : Bool → Bool, ∀ b, g b=b) ∧ ¬ ∃ y : Bool, ∀ b, y=b := by
  Hint "考虑直接原样回答观测。输入 `constructor`。"
  Hint (hidden := true) "若应答固定，分别检查它等于假和等于真。"
  constructor
  ·
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨fun b => b,fun _ => rfl⟩`。"
    exact ⟨fun b => b,fun _ => rfl⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨y,h⟩`。"
    rintro ⟨y,h⟩
    Hint (strict := true) "这一步可用 `Bool.false_ne_true`。两个布尔构造子的值不同。"
    Hint (strict := true) (hidden := true) "输入 `exact Bool.false_ne_true (({h} false).symm.trans ({h} true))`。"
    exact Bool.false_ne_true ((h false).symm.trans (h true))

Conclusion "观测顺序改变了谁可以依赖谁；这里的差异由两个布尔输入直接证实。"
