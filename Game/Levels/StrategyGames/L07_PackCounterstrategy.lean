import Game.Levels.StrategyGames.L02_ChooseByObservation
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 7
Title "从各行的反应组装对手策略"
Introduction "竞技场已经为每个先手行动找到了至少一个失败应答。后手需要一份完整策略，而不是每次比赛都重新寻找见证。\n\n利用第 2 关的布尔应答构造，将先手的两个可能行动分别对应到一个反制回答。"

Statement (pay : Bool → Bool → Bool) (h : ∀ a, ∃ b, pay a b=false) : ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false := by
  Hint "将 h 分别应用到 false 和 true，得到两份失败应答的存在证明。"
  Hint (hidden := true) "用 `OdysseyGame.respond (fun a b => pay a b=false) (h false) (h true)`。"
  exact OdysseyGame.respond (fun a b => pay a b=false) (h false) (h true)

Conclusion "从两行存在性证据可以组装后手的完整反策略。回答允许依赖先手实际行动，因此不要求两行选出相同的布尔值。"

/-- 把逐行失败见证合成为后手的反制策略。 -/
theorem OdysseyGame.pack (pay : Bool → Bool → Bool) (h : ∀ a, ∃ b, pay a b=false) : ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false :=
  MyGame.StrategyGames.level7 pay h

/-- 把逐行失败见证合成为后手的反制策略。 -/
TheoremDoc OdysseyGame.pack as "OdysseyGame.pack" in "路径与策略"
NewTheorem OdysseyGame.pack
