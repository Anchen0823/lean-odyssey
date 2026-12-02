import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

namespace OdysseyTest.Continuity

/-- 从连续性读出输入半径 -/
theorem radius (f : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x, |x-a| < δ → |f x-f a| < ε := by
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hf ε he
  refine ⟨δ, hd, ?_⟩
  simpa only [Real.dist_eq] using (fun (x : ℝ) => @h x)

/-- 恒等函数沿用误差半径 -/
theorem identityMap (a : ℝ) : ContinuousAt (fun x : ℝ => x) a := by
  exact continuousAt_id

/-- 平移保持距离 -/
theorem translation (c a : ℝ) : ContinuousAt (fun x : ℝ => x+c) a := by
  exact continuousAt_id.add continuousAt_const

/-- 绝对值函数连续 -/
theorem absoluteValue (a : ℝ) : ContinuousAt (fun x : ℝ => |x|) a := by
  exact continuous_abs.continuousAt

/-- 误差放大三倍 -/
theorem triple (a : ℝ) : ContinuousAt (fun x : ℝ => 3*x) a := by
  exact continuousAt_const.mul continuousAt_id

/-- 沿着复合逆向选择两个半径 -/
theorem composeMaps (f g : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) : ContinuousAt (fun x => g (f x)) a := by
  exact hg.comp hf

/-- 把连续函数应用于收敛数列 -/
theorem sequenceImage (f : ℝ → ℝ) (u : ℕ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  exact hf.tendsto.comp hu

/-- 挑战：平方函数在零点连续 -/
theorem squareAtZero : ContinuousAt (fun x : ℝ => x^2) 0 := by
  exact continuousAt_id.pow 2

/-- 挑战：用任意半径内的点否定连续性 -/
theorem jumpAtZero : ¬ ContinuousAt (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) 0 := by
  intro hc
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  have neg : -(r/3) < 0 := by linarith
  have hx : dist (-(r/3)) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_neg neg]; linarith
  have bad := h hx
  norm_num [neg, Real.dist_eq] at bad

end OdysseyTest.Continuity
