import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OdysseyTest.Distance

/-- 已知误差方向 -/
theorem positiveError (x c : ℝ) (h : c ≤ x) : |x - c| = x - c := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr h)]

/-- 从中心向左量距离 -/
theorem leftError (x c : ℝ) (h : x ≤ c) : |x - c| = c - x := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

/-- 把一个误差界拆成两个 -/
theorem twoBounds (e r : ℝ) (h : |e| ≤ r) : -r ≤ e ∧ e ≤ r := by
  exact ⟨(neg_abs_le e).trans' (neg_le_neg h), (le_abs_self e).trans h⟩

/-- 把误差区间移到中心 -/
theorem interval (x c r : ℝ) : |x - c| ≤ r ↔ c - r ≤ x ∧ x ≤ c + r := by
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := abs_sub_le_iff.mp h
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    apply abs_sub_le_iff.mpr
    constructor <;> linarith

/-- 交换端点 -/
theorem swapEnds (x y : ℝ) : |x - y| = |y - x| := by
  exact abs_sub_comm x y

/-- 合并两项误差 -/
theorem sumError (x y r s : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ s) : |x + y| ≤ r + s := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  obtain ⟨kl, ku⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor <;> linarith

/-- 经过中间点 -/
theorem waypoint (x y z r s : ℝ) (hxy : |x - y| ≤ r) (hyz : |y - z| ≤ s) : |x - z| ≤ r + s := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hxy hyz)

/-- 绝对值会放大误差吗 -/
theorem magnitude (x y r : ℝ) (h : |x - y| ≤ r) : |(|x| - |y|)| ≤ r := by
  have h₁ := abs_sub_le x y 0
  have h₂ := abs_sub_le y x 0
  simp only [sub_zero] at h₁ h₂
  rw [abs_sub_comm y x] at h₂
  apply abs_le.mpr
  constructor <;> linarith

end OdysseyTest.Distance
