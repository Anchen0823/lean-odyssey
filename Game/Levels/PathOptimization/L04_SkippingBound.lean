import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 4
Title "跳过一个位置的上界"
Introduction "路径前方多了一个候选位置 x。调度员担心重新规划后，原来的最佳收益反而可能下降。\n\n新位置并不一定要选。递归规格比较跳过首项与选择首项后跳过邻居的收益，其中跳过首项保留了原路径的最优值。"

Statement (x : ℕ) (xs : List ℕ) : optimum xs ≤ optimum (x::xs) := by
  Hint "对 xs 分成空列表和非空列表两种情况，查看 optimum 的对应定义。"
  Hint (hidden := true) "空尾段用 `Nat.zero_le x`；非空尾段用 `le_max_left _ _`。"
  cases xs with
  | nil => exact Nat.zero_le x
  | cons y ys => exact le_max_left _ _

Conclusion "增加可选位置不会降低最优值，因为原方案仍然可以通过跳过新位置实现。这个简单的上界关系将在合法方案的归纳证明中使用。"

/-- 舍弃首项后的最佳得分不大于原路径。 -/
theorem OdysseyDP.skipBound (x : ℕ) (xs : List ℕ) : optimum xs ≤ optimum (x::xs) :=
  MyGame.PathOptimization.level4 x xs

/-- 舍弃首项后的最佳得分不大于原路径。 -/
TheoremDoc OdysseyDP.skipBound as "OdysseyDP.skipBound" in "路径与策略"

/-- 零是每个自然数的下界。 -/
TheoremDoc Nat.zero_le as "Nat.zero_le" in "路径与策略"
NewTheorem OdysseyDP.skipBound Nat.zero_le
