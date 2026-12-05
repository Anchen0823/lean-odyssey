import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 6
Title "从规范分解读出商"
Introduction "档案员手中已有一个任意商余证书，而不是程序的实际输出。他想确认，这份证书中的 q 是否与标准自然数除法 n/d 的结果一致。\n\n重建等式给出 n=d*q+r，余数界 r<d 保证 r/d=0。整理表达式，让完整的 d 的倍数位于加法右侧，便能使用库中的加倍数除法公式。"

Statement (n d q r : ℕ) (hd : 0<d) (h : n=d*q+r) (hr : r<d) : n/d=q := by
  Hint "先用 h 将 n 替换为 d*q+r，再调整加法、乘法顺序，使其匹配 `Nat.add_mul_div_right`。"
  Hint (hidden := true) "使用 `Nat.div_eq_of_lt hr` 将余数的商化为零，并用 `Nat.zero_add` 完成。"
  rw [h, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]

Conclusion "规范范围内的余数不会再贡献一个完整的除数，因此标准除法只能返回 q。没有余数界，重建等式本身并不足以唯一确定商。"

/-- 由重建等式和余数上界可唯一读出标准商。 -/
theorem OdysseyDiv.read (n d q r : ℕ) (hd : 0<d) (h : n=d*q+r) (hr : r<d) : n/d=q :=
  MyGame.CertifiedDivision.level6 n d q r hd h hr

/-- 由重建等式和余数上界可唯一读出标准商。 -/
TheoremDoc OdysseyDiv.read as "OdysseyDiv.read" in "商余算法"

/-- 先加上除数的整数倍再除以该数，可读出所增加的商。 -/
TheoremDoc Nat.add_mul_div_right as "Nat.add_mul_div_right" in "强归纳与商余算法"

/-- 小于除数的自然数除以该数所得商为零。 -/
TheoremDoc Nat.div_eq_of_lt as "Nat.div_eq_of_lt" in "强归纳与商余算法"

/-- 交换两个自然数加数的次序。 -/
TheoremDoc Nat.add_comm as "Nat.add_comm" in "商余算法"

/-- 零加一个自然数等于该自然数。 -/
TheoremDoc Nat.zero_add as "Nat.zero_add" in "商余算法"
NewTheorem OdysseyDiv.read Nat.add_mul_div_right Nat.div_eq_of_lt Nat.add_comm Nat.zero_add
