import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 8
Title "挑战：一个数列的两个极限"
Introduction "两位绘图师对同一座灯塔给出了不同的候选极限 a、b。他们各自声称拥有完整的收敛证书。你需要判断这些记录是否能够同时成立。\n\n这是独立挑战。已知同一数列分别收敛于 a 与 b，请证明 a = b。"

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

Conclusion "如果两个候选极限不同，它们的距离为正。取该距离的一半作为共同误差预算，在足够靠后的同一项上使用两份估计，三角不等式便产生矛盾。"

/-- 假设结论不成立，把目标改为推出矛盾。 -/
TacticDoc by_contra
NewTactic by_contra

/-- 交换两点的顺序不改变距离。 -/
TheoremDoc dist_comm as "dist_comm" in "极限与级数"

/-- 经过第三点的两段距离之和控制直达距离。 -/
TheoremDoc dist_triangle as "dist_triangle" in "极限与级数"
NewTheorem dist_comm dist_triangle
