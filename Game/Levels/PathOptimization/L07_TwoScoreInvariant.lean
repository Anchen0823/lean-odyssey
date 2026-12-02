import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 7
Title "一次遍历保存的两个数"
Introduction "证明一次递归返回的第一项是完整路径的最优值，第二项是去掉首位置后的最优值。"

Statement (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) := by
  Hint "处理首位置只需要尾部的最优值以及再向后移动一次的最优值。"
  Hint (hidden := true) "对列表归纳，让同一归纳假设同时说明这两个数。"
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (max (scores xs).1 (x+(scores xs).2),(scores xs).1)=_
    rw [ih]
    cases xs with
    | nil => simp [optimum]
    | cons y ys => rfl

Conclusion "这说明代码每个输入位置只需要一次递归调用。"

/-- 单遍递归返回当前路径和尾路径的两个最佳值。 -/
theorem OdysseyDP.pair (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) :=
  MyGame.PathOptimization.level7 xs

/-- 单遍递归返回当前路径和尾路径的两个最佳值。 -/
TheoremDoc OdysseyDP.pair as "OdysseyDP.pair" in "路径规划"
NewTheorem OdysseyDP.pair

/-- 一次递归返回当前及尾路径的两项最佳得分。 -/
DefinitionDoc OdysseyPath.scores as "OdysseyPath.scores" in "路径选择与动态规划"
NewDefinition OdysseyPath.scores
