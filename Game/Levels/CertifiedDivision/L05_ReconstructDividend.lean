import Game.Levels.CertifiedDivision.L03_LiftCertificate
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 5
Title "商余数重建输入"
Introduction "余数界已经验证，工程师接下来核验商与余数是否真的对应原输入。仅有余数小于除数，还不能说明程序计算出了正确的商余对。\n\n目标是 n=d*q+r，其中 q、r 分别由程序的两个返回字段读取。仍沿程序的停止与递归分支做强归纳，并利用第 3 关的证书提升。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 := by
  Hint "用 `induction n using Nat.strong_induction_on with`，展开 divide 并拆分条件。"
  Hint (hidden := true) "停止分支 `simp`；递归分支用 `OdysseyDiv.lift n d _ _ (by omega) (ih (n-d) (by omega))`。"
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divide]
    split
    · simp
    · exact OdysseyDiv.lift n d _ _ (by omega) (ih (n-d) (by omega))

Conclusion "程序的返回结果满足重建方程。它与上一关的余数界共同构成标准自然数除法的功能规格。"

/-- 除数乘输出商加余数能够还原被除数。 -/
theorem OdysseyDiv.rebuild (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 :=
  MyGame.CertifiedDivision.level5 d hd n

/-- 除数乘输出商加余数能够还原被除数。 -/
TheoremDoc OdysseyDiv.rebuild as "OdysseyDiv.rebuild" in "商余与归纳"
NewTheorem OdysseyDiv.rebuild
