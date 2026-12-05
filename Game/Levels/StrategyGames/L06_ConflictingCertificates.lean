import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 6
Title "两种对抗证书互斥"
Introduction "两位裁判分别提交了胜负证书：一位声称先手有一个能应对所有回答的行动，另一位声称后手能对每个先手行动选出使其失败的回答。\n\n假设两份证书同时存在。取出先手选择 a，再让后手使用自己的函数回复 a；同一局结果将受到两份相反的要求。"

Statement {A B : Type*} (win : A → B → Prop) (first : ∃ a, ∀ b, win a b) : ¬ ∃ reply : A → B, ∀ a, ¬ win a (reply a) := by
  Hint "取出 first 中的 a 与 all，再从假设的后手证书取出 reply 与 stop。"
  Hint (hidden := true) "`all (reply a)` 是获胜证明，`stop a` 正好否定它；用 `exact stop a (all (reply a))`。"
  obtain ⟨a,all⟩ := first
  rintro ⟨reply,stop⟩
  exact stop a (all (reply a))

Conclusion "先手的保证获胜行动与后手的保证失败策略不可能同时存在。这项互斥性不依赖行动集有限，只需要正确处理策略的量词顺序。"
