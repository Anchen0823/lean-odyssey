import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 6
Title "消去一个变量的四条约束"
Introduction "x 有两个下界和两个上界。证明可行性与每个下界都不超过每个上界完全等价。\n\n相关练习：[把两段预算化成区间](../intervalfeasibility/5)。"

Statement (a b u v : ℝ) : (∃ x, (a≤x ∧ b≤x) ∧ x≤u ∧ x≤v) ↔ (a≤u ∧ a≤v) ∧ b≤u ∧ b≤v := by
  Hint "正向连接每对下界与上界。输入 `constructor`。"
  Hint (hidden := true) "反向可选最大下界，也可选最小上界。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨x,⟨ha,hb⟩,hu,hv⟩`。"
    rintro ⟨x,⟨ha,hb⟩,hu,hv⟩
    Hint (strict := true) "这一步可用 `le_trans`。连接 a ≤ b 与 b ≤ c。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨⟨le_trans {ha} {hu},le_trans {ha} {hv}⟩,le_trans {hb} {hu},le_trans {hb} {hv}⟩`。"
    exact ⟨⟨le_trans ha hu,le_trans ha hv⟩,le_trans hb hu,le_trans hb hv⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨⟨au,av⟩,bu,bv⟩`。"
    rintro ⟨⟨au,av⟩,bu,bv⟩
    Hint (strict := true) "这一步可用 `le_max_left`。左侧下标不超过两个下标的最大值。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨max a b,⟨le_max_left _ _,le_max_right _ _⟩,max_le {au} {bu},max_le {av} {bv}⟩`。"
    exact ⟨max a b,⟨le_max_left _ _,le_max_right _ _⟩,max_le au bu,max_le av bv⟩

Conclusion "从上下界交叉配对可以消去变量，同时保留可恢复解的见证。"

/-- 两项共享的上界也是最大值的上界。 -/
TheoremDoc max_le as "max_le" in "序与不等式"
NewTheorem max_le
