import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 6
Title "两种对抗证书互斥"
Introduction "若存在一个能应对任意回答的先手行动，证明后手不可能有一个让每个先手行动失败的应答函数。\n\n相关练习：[为失败的一行找到反应](../strategygames/5)。"

Statement {A B : Type*} (win : A → B → Prop) (first : ∃ a, ∀ b, win a b) : ¬ ∃ reply : A → B, ∀ a, ¬ win a (reply a) := by
  Hint "取出先手的见证，再让后手应对此行动。输入 `obtain ⟨a,all⟩ := first`。"
  Hint (hidden := true) "同一格收益将同时得到正面证据和它的否定。"
  obtain ⟨a,all⟩ := first
  Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨reply,stop⟩`。"
  rintro ⟨reply,stop⟩
  Hint (strict := true) "从 `{stop}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
  Hint (strict := true) (hidden := true) "输入 `exact {stop} {a} ({all} ({reply} {a}))`。"
  exact stop a (all (reply a))

Conclusion "不论行动集大小，两份证据都会在同一次实际对局中矛盾。"
