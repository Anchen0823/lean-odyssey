import Game.Levels.CertifiedDivision.L06_ExtractQuotient
import Game.Levels.CertifiedDivision.L05_ReconstructDividend
import Game.Levels.CertifiedDivision.L04_BoundAllRemainders
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 9
Title "递归程序与标准商余完全一致"
Introduction "通信站迎来最终验收：递归扣减程序必须与标准自然数除法及取余在所有正除数、所有输入上完全一致。\n\n这是独立综合挑战。请分别证明程序返回的第一项等于 n/d、第二项等于 n%d，并将它们组合成有序对的等式。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : divide d hd n=(n/d,n%d) := by
  apply Prod.ext
  · exact (OdysseyDiv.read n d _ _ hd (OdysseyDiv.rebuild d hd n) (OdysseyDiv.bound d hd n)).symm
  · have a := OdysseyDiv.rebuild d hd n
    have b := Nat.div_add_mod n d
    have u := OdysseyDiv.read n d _ _ hd a (OdysseyDiv.bound d hd n)
    rw [u] at b
    exact Nat.add_left_cancel (a.symm.trans b.symm)

Conclusion "下降度量证明了递归终止，余数界与重建方程建立了输出规格，规范商余的唯一性又将规格连接到标准运算。通信站得到了一份不依赖测试样本的全输入正确性保证。"

/-- 自然数可以写成除数乘商加余数。 -/
TheoremDoc Nat.div_add_mod as "Nat.div_add_mod" in "强归纳与商余算法"

/-- 等式两侧可以消去相同的左加数。 -/
TheoremDoc Nat.add_left_cancel as "Nat.add_left_cancel" in "强归纳与商余算法"
NewTheorem Nat.div_add_mod Nat.add_left_cancel
