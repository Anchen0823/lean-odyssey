import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 3
Title "把较小输入的证书提升一步"
Introduction "已知较小输入能写成除数乘商加余数，恢复原输入的分解。"

Statement (n d q r : ℕ) (step : d≤n) (h : n-d=d*q+r) : n=d*(q+1)+r := by
  Hint "恢复刚扣掉的一份除数。"
  Hint (hidden := true) "用乘法分配律将增加的一份并入商。"
  rw [Nat.mul_add, Nat.mul_one]
  omega

Conclusion "每次回溯恰好让商增加一。"

/-- 把递归子问题中的重建等式提升到原输入。 -/
theorem OdysseyDiv.lift (n d q r : ℕ) (step : d≤n) (h : n-d=d*q+r) : n=d*(q+1)+r :=
  MyGame.CertifiedDivision.level3 n d q r step h

/-- 把递归子问题中的重建等式提升到原输入。 -/
TheoremDoc OdysseyDiv.lift as "OdysseyDiv.lift" in "商余算法"

/-- 自然数的乘法对右侧加法可分配。 -/
TheoremDoc Nat.mul_add as "Nat.mul_add" in "强归纳与商余算法"
NewTheorem OdysseyDiv.lift Nat.mul_add
