import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 6
Title "两种对抗证书互斥"
Introduction "若存在一个能应对任意回答的先手行动，证明后手不可能有一个让每个先手行动失败的应答函数。"

Statement {A B : Type*} (win : A → B → Prop) (first : ∃ a, ∀ b, win a b) : ¬ ∃ reply : A → B, ∀ a, ¬ win a (reply a) := by
  Hint "取出先手的见证，再让后手应对此行动。"
  Hint (hidden := true) "同一格收益将同时得到正面证据和它的否定。"
  obtain ⟨a,all⟩ := first
  rintro ⟨reply,stop⟩
  exact stop a (all (reply a))

Conclusion "不论行动集大小，两份证据都会在同一次实际对局中矛盾。"
