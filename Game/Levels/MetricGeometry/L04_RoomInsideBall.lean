import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 4
Title "在球内再放一个球"
Introduction "给球内的点选择一个严格正的半径，使新球完全位于原球内。"

Statement {α : Type*} [MetricSpace α] (x y : α) (r : ℝ) (hy : y ∈ Metric.ball x r) : ∃ ε > 0, Metric.ball y ε ⊆ Metric.ball x r := by
  Hint "剩余空间是原半径减去 y 到中心的距离。"
  Hint (hidden := true) "可直接取剩余距离，也可取它的一半。"
  have inside := Metric.mem_ball.mp hy
  refine ⟨r-dist y x, sub_pos.mpr inside, ?_⟩
  intro z hz
  have small := Metric.mem_ball.mp hz
  apply Metric.mem_ball.mpr
  linarith [dist_triangle z y x]

Conclusion "球内点的任意小扰动仍可留在球内。"
