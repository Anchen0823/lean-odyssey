import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 6
Title "从规范分解读出商"
Introduction "若余数满足严格上界，证明用标准自然数除法读回的商就是证书中的商。\n\n相关练习：[商余数重建输入](../certifieddivision/5)。"

Statement (n d q r : ℕ) (hd : 0<d) (h : n=d*q+r) (hr : r<d) : n/d=q := by
  Hint "把完整倍数放在余数后面。"
  Hint (hidden := true) "余数除以正除数的商为零。 输入 `rw [h, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]`。"
  rw [h, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]

Conclusion "只要余数在指定区间，商就唯一。"

/-- 由重建等式和余数上界可唯一读出标准商。 -/
theorem OdysseyDiv.read (n d q r : ℕ) (hd : 0<d) (h : n=d*q+r) (hr : r<d) : n/d=q :=
  MyGame.CertifiedDivision.level6 n d q r hd h hr

/-- 由重建等式和余数上界可唯一读出标准商。 -/
TheoremDoc OdysseyDiv.read as "OdysseyDiv.read" in "商余与归纳"

/-- 先加上除数的整数倍再除以该数，可读出所增加的商。 -/
TheoremDoc Nat.add_mul_div_right as "Nat.add_mul_div_right" in "商余与归纳"

/-- 小于除数的自然数除以该数所得商为零。 -/
TheoremDoc Nat.div_eq_of_lt as "Nat.div_eq_of_lt" in "商余与归纳"

/-- 交换两个自然数加数的次序。 -/
TheoremDoc Nat.add_comm as "Nat.add_comm" in "商余与归纳"

/-- 零加一个自然数等于该自然数。 -/
TheoremDoc Nat.zero_add as "Nat.zero_add" in "商余与归纳"
NewTheorem OdysseyDiv.read Nat.add_mul_div_right Nat.div_eq_of_lt Nat.add_comm Nat.zero_add
