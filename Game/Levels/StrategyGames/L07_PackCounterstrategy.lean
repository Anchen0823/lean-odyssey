import Game.Levels.StrategyGames.L02_ChooseByObservation
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 7
Title "从各行的反应组装对手策略"
Introduction "收益表的每一行都至少有一个使先手失败的回答，构造一份对全部先手行动有效的后手策略。\n\n相关练习：[两种对抗证书互斥](../strategygames/6)。"

Statement (pay : Bool → Bool → Bool) (h : ∀ a, ∃ b, pay a b=false) : ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false := by
  Hint "分别在两种先手行动处提取失败应答。"
  Hint (hidden := true) "把两个见证组成随行号选择的函数。 输入 `exact OdysseyGame.respond (fun a b => pay a b=false) (h false) (h true)`。"
  exact OdysseyGame.respond (fun a b => pay a b=false) (h false) (h true)

Conclusion "反应可以存在不同的行中，策略按先手实际行动选择相应回答。"

/-- 把逐行失败见证合成为后手的反制策略。 -/
theorem OdysseyGame.pack (pay : Bool → Bool → Bool) (h : ∀ a, ∃ b, pay a b=false) : ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false :=
  MyGame.StrategyGames.level7 pay h

/-- 把逐行失败见证合成为后手的反制策略。 -/
TheoremDoc OdysseyGame.pack as "OdysseyGame.pack" in "路径与策略"
NewTheorem OdysseyGame.pack
