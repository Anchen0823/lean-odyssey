import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

namespace OdysseyTest.CertifiedDivision

/-- 余量小于除数时停机 -/
theorem stopBelowDivisor (n d : ℕ) (hd : 0<d) (h : n<d) : divide d hd n=(0,n) := by
  conv_lhs => rw [divide]
  simp [h]

/-- 递归调用严格下降 -/
theorem decreasingMeasure (n d : ℕ) (hd : 0<d) (step : d≤n) : n-d<n := by
  exact Nat.sub_lt (by omega) hd

/-- 把较小输入的证书提升一步 -/
theorem liftCertificate (n d q r : ℕ) (step : d≤n) (h : n-d=d*q+r) : n=d*(q+1)+r := by
  calc
    n = n-d+d := by omega
    _ = d*(q+1)+r := by rw [h]; ring

/-- 所有停机余量都合格 -/
theorem boundAllRemainders (d : ℕ) (hd : 0<d) (n : ℕ) : (divide d hd n).2<d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases stop : n<d
    · rw [divide, dite_eq_left stop]; exact stop
    · rw [divide, dite_eq_right stop]; exact ih _ (by omega)

/-- 商余数重建输入 -/
theorem reconstructDividend (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases stop : n<d
    · rw [divide, dite_eq_left stop]; simp
    · rw [divide, dite_eq_right stop]; dsimp only
      have child := ih (n-d) (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega

/-- 从规范分解读出商 -/
theorem extractQuotient (n d q r : ℕ) (hd : 0<d) (h : n=d*q+r) (hr : r<d) : n/d=q := by
  subst n
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hd]
  simp [Nat.div_eq_of_lt hr]

/-- 在倍数边界跨越一步 -/
theorem thresholdJump (d : ℕ) (hd : 0<d) : divide d hd (d-1)=(0,d-1) ∧ divide d hd d=(1,0) := by
  have zero : divide d hd 0=(0,0) := by rw [divide,dite_eq_left hd]
  constructor
  · rw [divide,dite_eq_left (by omega)]
  · rw [divide,dite_eq_right (by omega),Nat.sub_self,zero]

/-- 两份执行证书必须一致 -/
theorem uniqueTranscript (n d q r q' r' : ℕ) (hd : 0<d) (a : n=d*q+r) (b : n=d*q'+r') (ha : r<d) (hb : r'<d) : q=q' ∧ r=r' := by
  have u := extractQuotient n d q r hd a ha
  have v := extractQuotient n d q' r' hd b hb
  obtain rfl : q=q' := by omega
  exact ⟨rfl, Nat.add_left_cancel (a.symm.trans b)⟩

/-- 递归程序与标准商余完全一致 -/
theorem agreeWithDivision (d : ℕ) (hd : 0<d) (n : ℕ) : divide d hd n=(n/d,n%d) := by
  have a := reconstructDividend d hd n
  have bound := boundAllRemainders d hd n
  have q := extractQuotient n d _ _ hd a bound
  have standard := Nat.div_add_mod n d
  rw [q] at standard
  exact Prod.ext q.symm (Nat.add_left_cancel (a.symm.trans standard.symm))

end OdysseyTest.CertifiedDivision
