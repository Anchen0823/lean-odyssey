import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 4
Title "跳过一个位置的上界"
Introduction "证明旧路径前面多一个候选位置后，最优值不会变小。"

Statement (x : ℕ) (xs : List ℕ) : optimum xs ≤ optimum (x::xs) := by
  Hint "空尾段和非空尾段有不同的规格分支。"
  Hint (hidden := true) "非空时，跳过首位置是最大值中的一个候选。"
  cases xs with
  | nil => exact Nat.zero_le x
  | cons y ys => exact le_max_left _ _

Conclusion "跳过首位置可将任何尾段方案作为整体方案的候选。"

/-- 舍弃首项后的最佳得分不大于原路径。 -/
theorem OdysseyDP.skipBound (x : ℕ) (xs : List ℕ) : optimum xs ≤ optimum (x::xs) :=
  MyGame.PathOptimization.level4 x xs

/-- 舍弃首项后的最佳得分不大于原路径。 -/
TheoremDoc OdysseyDP.skipBound as "OdysseyDP.skipBound" in "路径与策略"

/-- 零是每个自然数的下界。 -/
TheoremDoc Nat.zero_le as "Nat.zero_le" in "路径与策略"
NewTheorem OdysseyDP.skipBound Nat.zero_le
