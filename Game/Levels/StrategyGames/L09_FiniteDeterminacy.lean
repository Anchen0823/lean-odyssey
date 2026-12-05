import Game.Levels.StrategyGames.L07_PackCounterstrategy
import Game.Levels.StrategyGames.L05_RefuteOneRow
import Game.Levels.StrategyGames.L02_ChooseByObservation
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 9
Title "挑战：为任意两回合布尔对局给出胜方证书"
Introduction "给任意布尔收益表，证明要么先手有保证获胜的行动，要么后手有保证先手失败的应答策略。\n\n看清双方选择的先后顺序，尤其是后手的应答可以依赖哪一步行动。 需要回看相关练习时，可打开[从各行的反应组装对手策略](../strategygames/7)。"

Statement (pay : Bool → Bool → Bool) : (∃ a, ∀ b, pay a b=true) ∨ ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false := by
  by_cases winner : ∃ a, ∀ b, pay a b=true
  · exact Or.inl winner
  · right
    apply OdysseyGame.pack pay
    intro a
    apply OdysseyGame.escape (pay a)
    exact fun h => winner ⟨a,h⟩

Conclusion "有限完全信息的两回合对局总能决定一方。后手可见先手行动是这个语义的组成部分。"
