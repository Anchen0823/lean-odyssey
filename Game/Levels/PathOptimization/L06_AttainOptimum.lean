import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 6
Title "组装达到上界的方案"
Introduction "规格已经提供了所有方案的共同上界。调度员还需要实际找到一个合法记录，证明这个上界不是过于宽松的估计。\n\n沿 `optimum.induct` 的递归结构归纳。在至少两个位置的分支中，同时保留跳过首项和选取首项对应的子问题见证，再比较两种候选收益。"

Statement (xs : List ℕ) : ∃ chosen, Feasible xs chosen ∧ chosen.sum=optimum xs := by
  Hint "用 `induction xs using optimum.induct with`，获得两个递归子问题的存在性证据。"
  Hint (hidden := true) "在 case3 中按两个候选值的大小分类，选择较优的一支，用 `Feasible.take` 或 `Feasible.skip` 组合见证，再用 `max_eq_right` 或 `max_eq_left` 化简。"
  induction xs using optimum.induct with
  | case1 => exact ⟨[],Feasible.empty,rfl⟩
  | case2 x => exact ⟨[x],Feasible.last x,by simp [optimum]⟩
  | case3 x y xs ihSkip ihTake =>
    by_cases better : optimum (y::xs) ≤ x+optimum xs
    · obtain ⟨tail,legal,val⟩ := ihTake
      exact ⟨x::tail,Feasible.take x y legal,by simp [optimum,max_eq_right better,val]⟩
    · obtain ⟨tail,legal,val⟩ := ihSkip
      exact ⟨tail,Feasible.skip x legal,by rw [val,optimum,max_eq_left (le_of_not_ge better)]⟩

Conclusion "最大值的一支总有可行见证，因此可以组合出恰好达到规格的方案。统一上界与可达性合在一起，才证明 optimum 是真正的最优值。"

/-- 存在一个得分达到规格上界的合法方案。 -/
theorem OdysseyDP.attain (xs : List ℕ) : ∃ chosen, Feasible xs chosen ∧ chosen.sum=optimum xs :=
  MyGame.PathOptimization.level6 xs

/-- 存在一个得分达到规格上界的合法方案。 -/
TheoremDoc OdysseyDP.attain as "OdysseyDP.attain" in "路径规划"

/-- 按最优得分规格的三个分支同时提供所需的归纳假设。 -/
TheoremDoc OdysseyPath.optimum.induct as "OdysseyPath.optimum.induct" in "路径选择与动态规划"

/-- 左项不大于右项时最大值等于右项。 -/
TheoremDoc max_eq_right as "max_eq_right" in "路径选择与动态规划"

/-- 右项不大于左项时最大值等于左项。 -/
TheoremDoc max_eq_left as "max_eq_left" in "路径选择与动态规划"

/-- 由线序中反向比较失败得到同向弱不等式。 -/
TheoremDoc le_of_not_ge as "le_of_not_ge" in "路径选择与动态规划"
NewTheorem OdysseyDP.attain OdysseyPath.optimum.induct max_eq_right max_eq_left le_of_not_ge
