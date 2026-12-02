import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 6
Title "组装达到上界的方案"
Introduction "证明每条路径都有一个合法选择，其权重之和恰好达到规格值。"

Statement (xs : List ℕ) : ∃ chosen, Feasible xs chosen ∧ chosen.sum=optimum xs := by
  Hint "同时保留跳过和选取两个子问题的见证。"
  Hint (hidden := true) "比较候选值，选择得分较大的那一支并构造合法记录。"
  induction xs using optimum.induct with
  | case1 => exact ⟨[],Feasible.empty,rfl⟩
  | case2 x => exact ⟨[x],Feasible.last x,by simp [optimum]⟩
  | case3 x y xs ihSkip ihTake =>
    by_cases better : optimum (y::xs) ≤ x+optimum xs
    · obtain ⟨tail,legal,val⟩ := ihTake
      exact ⟨x::tail,Feasible.take x y legal,by simp [optimum,max_eq_right better,val]⟩
    · obtain ⟨tail,legal,val⟩ := ihSkip
      exact ⟨tail,Feasible.skip x legal,by rw [val,optimum,max_eq_left (le_of_not_ge better)]⟩

Conclusion "上界有实际可行方案达到，因而确实是最大值。"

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
