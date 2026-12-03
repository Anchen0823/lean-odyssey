import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 5
Title "为失败的一行找到反应"
Introduction "若某一行动无法在所有应答下获胜，从两个可能应答中构造一个使布尔收益为假的具体反应。"

Statement (row : Bool → Bool) (h : ¬ ∀ b, row b=true) : ∃ b, row b=false := by
  Hint "先检查假，然后检查真。"
  Hint (hidden := true) "若两次都不能找到失败回答，就与已知的否定矛盾。"
  cases a : row false with
  | false => exact ⟨false,a⟩
  | true =>
    cases c : row true with
    | false => exact ⟨true,c⟩
    | true => exact False.elim (h (fun b => by cases b <;> assumption))

Conclusion "布尔可判定性和只有两个应答使构造反应成为有限检查。"

/-- 若布尔行并非恒真，可以找到一个假项。 -/
theorem OdysseyGame.escape (row : Bool → Bool) (h : ¬ ∀ b, row b=true) : ∃ b, row b=false :=
  MyGame.StrategyGames.level5 row h

/-- 若布尔行并非恒真，可以找到一个假项。 -/
TheoremDoc OdysseyGame.escape as "OdysseyGame.escape" in "路径与策略"
NewTheorem OdysseyGame.escape
