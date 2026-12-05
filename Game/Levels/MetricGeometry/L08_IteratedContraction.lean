import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 8
Title "挑战：量化多次迭代的误差"
Introduction "两艘船从不同位置出发，却使用同一个压缩修正函数。经过 n 轮修正后，导航员想知道它们之间的距离还能有多大。\n\n`f^[n]` 表示函数 f 的 n 次迭代，而不是函数值的 n 次幂。这是独立挑战，请证明题面给出的距离上界。"

Statement {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (n : ℕ) : dist (f^[n] x) (f^[n] y) ≤ (K:ℝ)^n*dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      _ ≤ (K:ℝ)*dist (f^[n] x) (f^[n] y) := hf.toLipschitzWith.dist_le_mul _ _
      _ ≤ (K:ℝ)*((K:ℝ)^n*dist x y) := mul_le_mul_of_nonneg_left ih K.coe_nonneg
      _ = _ := by ring

Conclusion "每多执行一轮，距离上界就再乘一个压缩系数 K。通过对迭代次数归纳，便可得到 K^n 形式的误差估计。"

/-- 将后继次数的迭代展开为在末尾再作用一次。 -/
TheoremDoc Function.iterate_succ_apply' as "Function.iterate_succ_apply'" in "度量与连续性"

/-- 迭代 n 次的倍率可以取原倍率的 n 次幂。 -/
TheoremDoc LipschitzWith.iterate as "LipschitzWith.iterate" in "度量与连续性"
NewTheorem Function.iterate_succ_apply' LipschitzWith.iterate
