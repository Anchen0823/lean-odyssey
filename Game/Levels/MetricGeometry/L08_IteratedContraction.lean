import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 8
Title "挑战：量化多次迭代的误差"
Introduction "对迭代次数归纳，给出两条轨道之间的距离界。\n\n左右两条轨道各有自己的起点，距离界应随相同的迭代次数变化。 需要回看相关练习时，可打开[压缩映射的不动点唯一](../metricgeometry/7)。"

Statement {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (n : ℕ) : dist (f^[n] x) (f^[n] y) ≤ (K:ℝ)^n*dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      _ ≤ (K:ℝ)*dist (f^[n] x) (f^[n] y) := hf.toLipschitzWith.dist_le_mul _ _
      _ ≤ (K:ℝ)*((K:ℝ)^n*dist x y) := mul_le_mul_of_nonneg_left ih K.coe_nonneg
      _ = _ := by ring

Conclusion "多一步迭代就多乘一个压缩系数。"

/-- 将后继次数的迭代展开为在末尾再作用一次。 -/
TheoremDoc Function.iterate_succ_apply' as "Function.iterate_succ_apply'" in "度量与连续性"

/-- 迭代 n 次的倍率可以取原倍率的 n 次幂。 -/
TheoremDoc LipschitzWith.iterate as "LipschitzWith.iterate" in "度量与连续性"
NewTheorem Function.iterate_succ_apply' LipschitzWith.iterate
