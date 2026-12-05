import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 8
Title "挑战：一个数列的两个极限"
Introduction "用同一项同时靠近两个候选极限的事实，独立证明极限唯一。\n\n`by_contra h` 开始反证：把“当前结论不成立”记作 h，此后目标是 False。接下来需要从 h 和已有假设推出矛盾。\n\n两个候选值对应同一条数列。最后交出的是候选值相等的证明。 需要回看相关练习时，可打开[为递减倒数列选阈值](../limits/7)。"

Statement (u : ℕ → ℝ) (a b : ℝ) (ha : Filter.Tendsto u Filter.atTop (𝓝 a)) (hb : Filter.Tendsto u Filter.atTop (𝓝 b)) : a = b := by
  by_contra h
  have hd : 0 < dist a b := dist_pos.mpr h
  have he : 0 < dist a b / 2 := by linarith
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp ha _ he
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hb _ he
  have left := hA (max A B) (le_max_left _ _)
  have right := hB (max A B) (le_max_right _ _)
  rw [dist_comm] at left
  linarith [dist_triangle a (u (max A B)) b]

Conclusion "若候选极限不同，取它们距离的一半就会产生矛盾。"

/-- 假设结论不成立，把目标改为推出矛盾。 -/
TacticDoc by_contra
NewTactic by_contra

/-- 交换两点的顺序不改变距离。 -/
TheoremDoc dist_comm as "dist_comm" in "极限与级数"

/-- 经过第三点的两段距离之和控制直达距离。 -/
TheoremDoc dist_triangle as "dist_triangle" in "极限与级数"
NewTheorem dist_comm dist_triangle
