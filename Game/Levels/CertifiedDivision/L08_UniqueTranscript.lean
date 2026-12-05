import Game.Levels.CertifiedDivision.L06_ExtractQuotient
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 8
Title "两份执行证书必须一致"
Introduction "通信站收到两份不同来源的商余记录。它们都能够重建同一个 n，且两份余数都严格小于 d。\n\n这是独立挑战。请证明两个商相等、两个余数也相等。题面要求同时完成这两项，而不是仅核验重建方程。"

Statement (n d q r q' r' : ℕ) (hd : 0<d) (a : n=d*q+r) (b : n=d*q'+r') (ha : r<d) (hb : r'<d) : q=q' ∧ r=r' := by
  have eqQ := (OdysseyDiv.read n d q r hd a ha).symm.trans (OdysseyDiv.read n d q' r' hd b hb)
  subst q'
  exact ⟨rfl, by omega⟩

Conclusion "两份证书中的商都等于标准自然数除法 n/d，因此商相等。代回重建方程后，余数也只能相等。规范范围使商余分解具有唯一性。"
