import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

namespace OdysseyTest.MetricGeometry

/-- 用两段路控制剩余距离 -/
theorem triangleBudget {α : Type*} [MetricSpace α] (x y z : α) : dist x z - dist y z ≤ dist x y := by
  exact sub_le_iff_le_add.mpr (dist_triangle x y z)

/-- 到固定地标的距离变化 -/
theorem distanceToLandmark {α : Type*} [MetricSpace α] (x y z : α) : |dist x z - dist y z| ≤ dist x y := by
  apply abs_le.mpr
  constructor
  · have h := dist_triangle y x z
    rw [dist_comm y x] at h
    linarith
  · linarith [dist_triangle x y z]

/-- 同中心球的包含 -/
theorem nestedRadii {α : Type*} [MetricSpace α] (x : α) (r s : ℝ) (hrs : r ≤ s) : Metric.ball x r ⊆ Metric.ball x s := by
  intro y hy
  exact lt_of_lt_of_le (Metric.mem_ball.mp hy) hrs

/-- 在球内再放一个球 -/
theorem roomInsideBall {α : Type*} [MetricSpace α] (x y : α) (r : ℝ) (hy : y ∈ Metric.ball x r) : ∃ ε > 0, Metric.ball y ε ⊆ Metric.ball x r := by
  have gap : 0 < r-dist y x := sub_pos.mpr hy
  use (r-dist y x)/2
  constructor
  · linarith
  · intro z hz
    change dist z y < (r-dist y x)/2 at hz
    change dist z x < r
    linarith [dist_triangle z y x]

/-- 两个开球不能重叠 -/
theorem separatedBalls {α : Type*} [MetricSpace α] (x y : α) (r s : ℝ) (h : r+s ≤ dist x y) : Disjoint (Metric.ball x r) (Metric.ball y s) := by
  rw [Set.disjoint_left]
  intro z zx zy
  change dist z x < r at zx
  change dist z y < s at zy
  linarith [dist_triangle_left x y z]

/-- 复合映射的误差倍率 -/
theorem lipschitzComposition {α β γ : Type*} [MetricSpace α] [MetricSpace β] [MetricSpace γ] {K L : ℝ≥0} (f : α → β) (g : β → γ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) (x y : α) : dist (g (f x)) (g (f y)) ≤ (L:ℝ)*K*dist x y := by
  calc
    _ ≤ (L:ℝ)*dist (f x) (f y) := hg.dist_le_mul _ _
    _ ≤ (L:ℝ)*((K:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) L.coe_nonneg
    _ = _ := by ring

/-- 压缩映射的不动点唯一 -/
theorem fixedPointUniqueness {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (hx : f x=x) (hy : f y=y) : x=y := by
  have bound := hf.toLipschitzWith.dist_le_mul x y
  rw [hx,hy] at bound
  apply dist_eq_zero.mp
  have small : (K:ℝ)<1 := hf.1
  have zero : (1-(K:ℝ))*dist x y ≤ 0 := by nlinarith
  rcases le_or_gt (dist x y) 0 with h | h
  · exact le_antisymm h dist_nonneg
  · nlinarith [mul_pos (sub_pos.mpr small) h]

/-- 挑战：量化多次迭代的误差 -/
theorem iteratedContraction {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (n : ℕ) : dist (f^[n] x) (f^[n] y) ≤ (K:ℝ)^n*dist x y := by
  simpa using (hf.toLipschitzWith.iterate n).dist_le_mul x y

/-- 挑战：所有初值收敛到同一不动点 -/
theorem banachLimit {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) : ∃! x : α, Function.IsFixedPt f x ∧ ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) := by
  let p := hf.fixedPoint f
  have attracts : ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 p) := fun y => hf.tendsto_iterate_fixedPoint y
  exact ⟨p,⟨hf.fixedPoint_isFixedPt,attracts⟩,fun x hx => hf.fixedPoint_unique hx.1⟩

end OdysseyTest.MetricGeometry
