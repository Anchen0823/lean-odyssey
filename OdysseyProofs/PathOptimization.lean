import OdysseyPath

open OdysseyPath

namespace OdysseyTest.PathOptimization

/-- 总能选择空方案 -/
theorem skipAll (xs : List ℕ) : Feasible xs [] := by
  induction xs with
  | nil => constructor
  | cons x _ ih => apply Feasible.skip x ih

/-- 相邻的两个位置不能全选 -/
theorem adjacentConflict : ¬ Feasible [3,4] [3,4] := by
  intro h
  nomatch h

/-- 看见两个端点的价值 -/
theorem numericalOptimum : optimum [8,9,8]=16 ∧ Feasible [8,9,8] [8,8] := by
  constructor
  · decide
  · exact Feasible.take _ _ (Feasible.last _)

/-- 跳过一个位置的上界 -/
theorem skippingBound (x : ℕ) (xs : List ℕ) : optimum xs ≤ optimum (x::xs) := by
  cases xs <;> simp [optimum]

/-- 任一可行方案都不会更好 -/
theorem everyScoreBounded (xs chosen : List ℕ) (legal : Feasible xs chosen) : chosen.sum ≤ optimum xs := by
  induction legal with
  | empty => rfl
  | skip x _ ih => exact Nat.le_trans ih (skippingBound x _)
  | last x => simp [optimum]
  | take x y _ ih => exact Nat.le_trans (Nat.add_le_add_left ih x) (le_max_right _ _)

/-- 组装达到上界的方案 -/
theorem attainOptimum (xs : List ℕ) : ∃ chosen, Feasible xs chosen ∧ chosen.sum=optimum xs := by
  induction xs using optimum.induct with
  | case1 => exact ⟨[],Feasible.empty,rfl⟩
  | case2 x => exact ⟨[x],Feasible.last x,by simp [optimum]⟩
  | case3 x y xs left right =>
    rcases le_total (x+optimum xs) (optimum (y::xs)) with skip | take
    · obtain ⟨ys,ok,hy⟩ := left
      exact ⟨ys,Feasible.skip x ok,by rw [hy,optimum,max_eq_left skip]⟩
    · obtain ⟨ys,ok,hy⟩ := right
      exact ⟨x::ys,Feasible.take _ _ ok,by simp [optimum,max_eq_right take,hy]⟩

/-- 一次遍历保存的两个数 -/
theorem twoScoreInvariant (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scores,ih]
    cases xs with
    | nil => simp [optimum]
    | cons y ys => rfl

/-- 挑战：一族始终误导贪心的输入 -/
theorem greedyCounterfamily (x : ℕ) (h : 2 ≤ x) : optimum [x,x+1,x]=2*x ∧ x+1 < optimum [x,x+1,x] := by
  have mid : max x (x+1)=x+1 := max_eq_right (by omega)
  have best : max (x+1) (x+x)=x+x := max_eq_right (by omega)
  simp [optimum,mid,best]
  omega

/-- 挑战：一次计算交付最优性证书 -/
theorem certifiedScore (xs : List ℕ) : ∃ ys, Feasible xs ys ∧ ys.sum=(scores xs).1 ∧ ∀ zs, Feasible xs zs → zs.sum ≤ ys.sum := by
  rw [twoScoreInvariant xs]
  obtain ⟨plan,legal,val⟩ := attainOptimum xs
  exact ⟨plan,legal,val,fun zs feasible => val ▸ everyScoreBounded xs zs feasible⟩

end OdysseyTest.PathOptimization
