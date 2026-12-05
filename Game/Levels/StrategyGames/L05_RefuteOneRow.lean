import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 5
Title "为失败的一行找到反应"
Introduction "裁判把先手某一固定行动的收益写成一行布尔表 `row`。已知这行不是对所有应答都为真，后手需要交出一个实际能让它失败的应答。\n\n这里只有两个可能回答，因此可以逐个检查。若两次检查都得到 true，就会反过来证明整行恒真。"

Statement (row : Bool → Bool) (h : ¬ ∀ b, row b=true) : ∃ b, row b=false := by
  Hint "先用 `cases a : row false` 检查第一格；若为假就直接构造见证。"
  Hint (hidden := true) "若第一格为真，再检查 `row true`。两格都为真时，可用 `fun b => by cases b <;> assumption` 反驳 h。"
  cases a : row false with
  | false => exact ⟨false,a⟩
  | true =>
    cases c : row true with
    | false => exact ⟨true,c⟩
    | true => exact False.elim (h (fun b => by cases b <;> assumption))

Conclusion "在有限布尔表上，从「并非所有都成功」可以显式构造失败见证。有限枚举与可判定性共同支持这一步，不必把它视为任意命题上的自动反例提取。"

/-- 若布尔行并非恒真，可以找到一个假项。 -/
theorem OdysseyGame.escape (row : Bool → Bool) (h : ¬ ∀ b, row b=true) : ∃ b, row b=false :=
  MyGame.StrategyGames.level5 row h

/-- 若布尔行并非恒真，可以找到一个假项。 -/
TheoremDoc OdysseyGame.escape as "OdysseyGame.escape" in "路径与策略"
NewTheorem OdysseyGame.escape
