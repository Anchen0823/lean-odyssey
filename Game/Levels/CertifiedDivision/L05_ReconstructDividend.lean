import Game.Levels.CertifiedDivision.L03_LiftCertificate
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 5
Title "商余数重建输入"
Introduction "证明除数乘返回的商再加返回的余数，总能还原输入。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 := by
  Hint "把目标拆成基础与递归两种情况。"
  Hint (hidden := true) "递归分支可调用之前的证书提升引理。"
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divide]
    split
    · simp
    · exact OdysseyDiv.lift n d _ _ (by omega) (ih (n-d) (by omega))

Conclusion "程序输出满足标准除法的重建方程。"

/-- 除数乘输出商加余数能够还原被除数。 -/
theorem OdysseyDiv.rebuild (d : ℕ) (hd : 0<d) (n : ℕ) : n=d*(divide d hd n).1+(divide d hd n).2 :=
  MyGame.CertifiedDivision.level5 d hd n

/-- 除数乘输出商加余数能够还原被除数。 -/
TheoremDoc OdysseyDiv.rebuild as "OdysseyDiv.rebuild" in "商余与归纳"
NewTheorem OdysseyDiv.rebuild
