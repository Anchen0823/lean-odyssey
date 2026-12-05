import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 6
Title "消去一个变量的四条约束"
Introduction "绘图师汇总四份水道测量记录，给出两个下界 a、b 与两个上界 u、v。工程师希望不直接搜索 x，就能判断四条约束是否相容。\n\n每个下界都必须不超过每个上界。若四种比较全部成立，选择较大的下界即可构造满足全部要求的位置。"

Statement (a b u v : ℝ) : (∃ x, (a≤x ∧ b≤x) ∧ x≤u ∧ x≤v) ↔ (a≤u ∧ a≤v) ∧ b≤u ∧ b≤v := by
  Hint "正向将每个下界分别经由 x 与两个上界连接，得到四条比较。"
  Hint (hidden := true) "反向取 `max a b`，用 `le_max_left`、`le_max_right` 证明下界，再用 `max_le` 证明两个上界。"
  constructor
  · rintro ⟨x,⟨ha,hb⟩,hu,hv⟩
    exact ⟨⟨le_trans ha hu,le_trans ha hv⟩,le_trans hb hu,le_trans hb hv⟩
  · rintro ⟨⟨au,av⟩,bu,bv⟩
    exact ⟨max a b,⟨le_max_left _ _,le_max_right _ _⟩,max_le au bu,max_le av bv⟩

Conclusion "消元不只是删除变量，而是建立等价规格：所有交叉比较成立，当且仅当原约束有解。反向构造的见证能够用于恢复原变量。"

/-- 两项共享的上界也是最大值的上界。 -/
TheoremDoc max_le as "max_le" in "区间约束与可行解"
NewTheorem max_le
