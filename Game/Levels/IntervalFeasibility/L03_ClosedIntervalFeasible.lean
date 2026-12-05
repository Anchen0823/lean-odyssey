import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 3
Title "闭区间何时有解"
Introduction "消去变量 x，精确刻画闭区间包含至少一个实数的条件。\n\n相关练习：[同时满足两个上界](../intervalfeasibility/2)。"

Statement (a b : ℝ) : (∃ x : ℝ, a≤x ∧ x≤b) ↔ a≤b := by
  Hint "从存在的点向两端使用不等式传递。输入 `constructor`。"
  Hint (hidden := true) "若两端相等，端点本身仍可作为见证。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨x,left,right⟩`。"
    rintro ⟨x,left,right⟩
    Hint (strict := true) "这一步可用 `le_trans`。连接 a ≤ b 与 b ≤ c。输入 `exact le_trans {left} {right}`。"
    exact le_trans left right
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ordered`。"
    intro ordered
    Hint (strict := true) "这一步可用 `le_rfl`。每个数都小于或等于自身。输入 `exact ⟨a,le_rfl,{ordered}⟩`。"
    exact ⟨a,le_rfl,ordered⟩

Conclusion "闭端点允许长度为零的可行集合。"

/-- 每个数都小于或等于自身。 -/
TheoremDoc le_rfl as "le_rfl" in "序与不等式"
NewTheorem le_rfl
