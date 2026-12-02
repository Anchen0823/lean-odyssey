import OdysseyProbability.Observations

open Odyssey

namespace OdysseyTest.Couplings

/-- 常值观测的事件概率 -/
theorem constantObservation {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (a : α) (s : Finset α) : P.observe (fun _ => a) s = (if a ∈ s then 1 else 0) := by
  split_ifs with h <;> simp [FiniteLaw.observe,h,P.total]

/-- 忽略零权重样本 -/
theorem zeroWeights {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (h : ∀ i, P.weight i ≠ 0 → X i=Y i) (s : Finset α) : P.observe X s=P.observe Y s := by
  unfold FiniteLaw.observe
  congr 1
  funext i
  by_cases z : P.weight i=0
  · simp [z]
  · rw [h i z]

/-- 同一个观测与自身比较 -/
theorem diagonalCoupling {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X : Ω → α) : P.mismatch X X=0 := by
  unfold FiniteLaw.mismatch
  simp

/-- 交换两个观测 -/
theorem swapCoupling {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) : P.mismatch X Y=P.mismatch Y X := by
  unfold FiniteLaw.mismatch
  congr 1
  funext i
  by_cases e : X i=Y i <;> simp [e,Ne.symm]

/-- 单边事件误差 -/
theorem eventUpperBound {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : P.observe X s ≤ P.observe Y s + P.mismatch X Y := by
  unfold FiniteLaw.observe FiniteLaw.mismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : X i=Y i <;> by_cases a : X i ∈ s <;> by_cases b : Y i ∈ s <;> simp_all [P.nonneg i]

/-- 串联两次近似 -/
theorem mismatchTriangle {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y Z : Ω → α) : P.mismatch X Z ≤ P.mismatch X Y + P.mismatch Y Z := by
  unfold FiniteLaw.mismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : X i=Y i
  · simp [a]
  · by_cases b : Y i=Z i <;> by_cases c : X i=Z i <;> simp_all [P.nonneg i]

/-- 把单边界合为绝对值界 -/
theorem couplingBound {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) : |P.observe X s-P.observe Y s| ≤ P.mismatch X Y := by
  rw [abs_sub_le_iff]
  have pos := eventUpperBound P X Y s
  have neg := eventUpperBound P Y X s
  rw [swapCoupling P Y X] at neg
  constructor <;> linarith

/-- 挑战：从测得的频率排除低失配 -/
theorem couplingObstruction {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : FiniteLaw Ω) (X Y : Ω → α) (s : Finset α) (hi : 9/10 ≤ P.observe X s) (lo : P.observe Y s ≤ 1/10) : 4/5 ≤ P.mismatch X Y := by
  have bound := couplingBound P X Y s
  have side := (abs_le.mp bound).2
  linarith

/-- 挑战：对任意失配率达到等号 -/
theorem sharpBinaryLaw (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : ∃ (X Y : Fin 2 → Bool) (s : Finset Bool), (FiniteLaw.twoPoint p hp h1).mismatch X Y=p ∧ |(FiniteLaw.twoPoint p hp h1).observe X s-(FiniteLaw.twoPoint p hp h1).observe Y s|=p := by
  refine ⟨fun _ => false,fun i => decide (i=0),{true},?_,?_⟩
  · simp [FiniteLaw.mismatch,FiniteLaw.twoPoint]
  · simp [FiniteLaw.observe,FiniteLaw.twoPoint,abs_of_nonneg hp]

end OdysseyTest.Couplings
