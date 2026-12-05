import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 3
Title "把较小输入的证书提升一步"
Introduction "一次扣减后，子程序已经证明剩余量 n−d 等于 d*q+r。工程师现在要把这份证书带回原输入。\n\n在递归分支 d≤n 下，可以将扣除的 d 加回去，再用乘法分配律把商增加一。"

Statement (n d q r : ℕ) (step : d≤n) (h : n-d=d*q+r) : n=d*(q+1)+r := by
  Hint "先用 `Nat.mul_add`、`Nat.mul_one` 展开目标中的 d*(q+1)。"
  Hint (hidden := true) "`rw [Nat.mul_add, Nat.mul_one]` 后，利用 step 与 h 交给 `omega`。"
  rw [Nat.mul_add, Nat.mul_one]
  omega

Conclusion "较小输入的重建等式能够提升为原输入的重建等式。余数不变、商增加一，正好对应程序回溯时的操作。"

/-- 把递归子问题中的重建等式提升到原输入。 -/
theorem OdysseyDiv.lift (n d q r : ℕ) (step : d≤n) (h : n-d=d*q+r) : n=d*(q+1)+r :=
  MyGame.CertifiedDivision.level3 n d q r step h

/-- 把递归子问题中的重建等式提升到原输入。 -/
TheoremDoc OdysseyDiv.lift as "OdysseyDiv.lift" in "商余算法"

/-- 自然数的乘法对右侧加法可分配。 -/
TheoremDoc Nat.mul_add as "Nat.mul_add" in "强归纳与商余算法"
NewTheorem OdysseyDiv.lift Nat.mul_add
