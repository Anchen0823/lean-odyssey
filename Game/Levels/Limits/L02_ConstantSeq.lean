import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 2
Title "常数列从第零项起收敛"
Introduction "一座灯塔已修好，每次都准确地发出读数 a。绘图师要求你证明这个常数列收敛到 a。\n\n这次收敛是目标，而不是已有假设。先用 ε–N 刻画把目标展开，再为任意正误差构造阈值。"

Statement (a : ℝ) : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (𝓝 a) := by
  Hint "用 `apply Metric.tendsto_atTop.mpr` 将收敛目标展开，再引入 ε 和它的正性证明。"
  Hint (hidden := true) "选 N = 0。对任意 n ≥ 0，距离 `dist a a` 为零，可以用 `simpa using he`（he 为 ε 的正性证明）。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  exact ⟨0, fun _ _ => by simpa using he⟩

Conclusion "常数列每项的误差都是零，因此 N = 0 就足以应付任何正误差。这是构造收敛证明最简单的例子。"
