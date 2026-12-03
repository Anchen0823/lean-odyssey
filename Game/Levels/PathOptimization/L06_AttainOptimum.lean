import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 6
Title "组装达到上界的方案"
Introduction "证明每条路径都有一个合法选择，其权重之和恰好达到规格值。\n\n相关练习：[任一可行方案都不会更好](../pathoptimization/5)。"

Statement (xs : List ℕ) : ∃ chosen, Feasible xs chosen ∧ chosen.sum=optimum xs := by
  Hint "同时保留跳过和选取两个子问题的见证。输入 `induction xs using optimum.induct`。"
  Hint (hidden := true) "比较候选值，选择得分较大的那一支并构造合法记录。"
  induction xs using optimum.induct with
  | case1 =>
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨[],Feasible.empty,rfl⟩`。"
    exact ⟨[],Feasible.empty,rfl⟩
  | case2 x =>
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨[{x}],Feasible.last {x},by simp [optimum]⟩`。"
    exact ⟨[x],Feasible.last x,by simp [optimum]⟩
  | case3 x y xs ihSkip ihTake =>
    Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases better : optimum ({y}::{xs}) ≤ {x}+optimum {xs}`。"
    by_cases better : optimum (y::xs) ≤ x+optimum xs
    ·
      Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨tail,legal,val⟩ := {ihTake}`。"
      obtain ⟨tail,legal,val⟩ := ihTake
      Hint (strict := true) "这一步可用 `max_eq_right`。左项不大于右项时最大值等于右项。"
      Hint (strict := true) (hidden := true) "输入 `exact ⟨{x}::{tail},Feasible.take {x} {y} {legal},by simp [optimum,max_eq_right {better},{val}]⟩`。"
      exact ⟨x::tail,Feasible.take x y legal,by simp [optimum,max_eq_right better,val]⟩
    ·
      Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨tail,legal,val⟩ := {ihSkip}`。"
      obtain ⟨tail,legal,val⟩ := ihSkip
      Hint (strict := true) "这一步可用 `max_eq_left`。右项不大于左项时最大值等于左项。"
      Hint (strict := true) (hidden := true) "输入 `exact ⟨{tail},Feasible.skip {x} {legal},by rw [{val},optimum,max_eq_left (le_of_not_ge {better})]⟩`。"
      exact ⟨tail,Feasible.skip x legal,by rw [val,optimum,max_eq_left (le_of_not_ge better)]⟩

Conclusion "上界有实际可行方案达到，因而确实是最大值。"

/-- 存在一个得分达到规格上界的合法方案。 -/
theorem OdysseyDP.attain (xs : List ℕ) : ∃ chosen, Feasible xs chosen ∧ chosen.sum=optimum xs :=
  MyGame.PathOptimization.level6 xs

/-- 存在一个得分达到规格上界的合法方案。 -/
TheoremDoc OdysseyDP.attain as "OdysseyDP.attain" in "路径与策略"

/-- 按最优得分规格的三个分支同时提供所需的归纳假设。 -/
TheoremDoc OdysseyPath.optimum.induct as "OdysseyPath.optimum.induct" in "路径与策略"

/-- 左项不大于右项时最大值等于右项。 -/
TheoremDoc max_eq_right as "max_eq_right" in "路径与策略"

/-- 右项不大于左项时最大值等于左项。 -/
TheoremDoc max_eq_left as "max_eq_left" in "路径与策略"

/-- 由线序中反向比较失败得到同向弱不等式。 -/
TheoremDoc le_of_not_ge as "le_of_not_ge" in "路径与策略"
NewTheorem OdysseyDP.attain OdysseyPath.optimum.induct max_eq_right max_eq_left le_of_not_ge
