import Game.Levels.CertifiedDivision.L06_ExtractQuotient
import Game.Levels.CertifiedDivision.L05_ReconstructDividend
import Game.Levels.CertifiedDivision.L04_BoundAllRemainders
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 9
Title "递归程序与标准商余完全一致"
Introduction "把递归分解、余数上界和商的唯一性合并，证明两个程序部件同时符合标准自然数除法。\n\n与标准运算比较时，一个分量应对应商，另一个分量应对应余数。 需要回看相关练习时，可打开[在倍数边界跨越一步](../certifieddivision/7)。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : divide d hd n=(n/d,n%d) := by
  apply Prod.ext
  · exact (OdysseyDiv.read n d _ _ hd (OdysseyDiv.rebuild d hd n) (OdysseyDiv.bound d hd n)).symm
  · have a := OdysseyDiv.rebuild d hd n
    have b := Nat.div_add_mod n d
    have u := OdysseyDiv.read n d _ _ hd a (OdysseyDiv.bound d hd n)
    rw [u] at b
    exact Nat.add_left_cancel (a.symm.trans b.symm)

Conclusion "递归实现的终止性与全输入功能正确性分别得到证明。"

/-- 自然数可以写成除数乘商加余数。 -/
TheoremDoc Nat.div_add_mod as "Nat.div_add_mod" in "商余与归纳"

/-- 等式两侧可以消去相同的左加数。 -/
TheoremDoc Nat.add_left_cancel as "Nat.add_left_cancel" in "商余与归纳"
NewTheorem Nat.div_add_mod Nat.add_left_cancel
