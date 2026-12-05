import Game.Levels.CertifiedDivision.L06_ExtractQuotient
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 8
Title "两份执行证书必须一致"
Introduction "已知两组商余数都能还原同一输入并满足余数界。证明它们逐项相同。\n\n两份记录都有重建式和余数界，结论应同时确定商与余数。 需要回看相关练习时，可打开[在倍数边界跨越一步](../certifieddivision/7)。"

Statement (n d q r q' r' : ℕ) (hd : 0<d) (a : n=d*q+r) (b : n=d*q'+r') (ha : r<d) (hb : r'<d) : q=q' ∧ r=r' := by
  have eqQ := (OdysseyDiv.read n d q r hd a ha).symm.trans (OdysseyDiv.read n d q' r' hd b hb)
  subst q'
  exact ⟨rfl, by omega⟩

Conclusion "有限范围内的余数让重建方程排除一切替代证书。"
