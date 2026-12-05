import Game.Levels.StrategyGames.L07_PackCounterstrategy
import Game.Levels.StrategyGames.L05_RefuteOneRow
import Game.Levels.StrategyGames.L02_ChooseByObservation
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 9
Title "挑战：为任意两回合布尔对局给出胜方证书"
Introduction "竞技场进入最终对局。先手从两个布尔行动中选择一个，后手观察这个行动后作出回答。收益表 pay 决定先手是否获胜。\n\n这是独立综合挑战。对于任意收益表，请提供二选一的胜方证书：先手的统一获胜行动，或后手对每个先手行动都能反制的应答函数。"

Statement (pay : Bool → Bool → Bool) : (∃ a, ∀ b, pay a b=true) ∨ ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false := by
  by_cases winner : ∃ a, ∀ b, pay a b=true
  · exact Or.inl winner
  · right
    apply OdysseyGame.pack pay
    intro a
    apply OdysseyGame.escape (pay a)
    exact fun h => winner ⟨a,h⟩

Conclusion "如果没有一行能够应付所有回答，每一行就存在失败应答，继而可以组成后手策略。有限完全信息的两回合对局因此具有这种确定性；改变观察与行动次序会改变问题。"
