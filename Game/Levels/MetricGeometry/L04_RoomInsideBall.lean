import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 4
Title "在球内再放一个球"
Introduction "给球内的点选择一个严格正的半径，使新球完全位于原球内。\n\n相关练习：[同中心球的包含](../metricgeometry/3)。"

Statement {α : Type*} [MetricSpace α] (x y : α) (r : ℝ) (hy : y ∈ Metric.ball x r) : ∃ ε > 0, Metric.ball y ε ⊆ Metric.ball x r := by
  Hint "剩余空间是原半径减去 y 到中心的距离。输入 `have inside := Metric.mem_ball.mp hy`。"
  Hint (hidden := true) "可直接取剩余距离，也可取它的一半。"
  have inside := Metric.mem_ball.mp hy
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨r-dist y x, sub_pos.mpr {inside}, ?_⟩`。"
  refine ⟨r-dist y x, sub_pos.mpr inside, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro z hz`。"
  intro z hz
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have small := Metric.mem_ball.mp {hz}`。"
  have small := Metric.mem_ball.mp hz
  Hint (strict := true) "用规则的结论对准当前目标，Lean 会显示为使用这条规则还需要证明的前提。输入 `apply Metric.mem_ball.mpr`。"
  apply Metric.mem_ball.mpr
  Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith [dist_triangle {z} y x]`。"
  linarith [dist_triangle z y x]

Conclusion "球内点的任意小扰动仍可留在球内。"
