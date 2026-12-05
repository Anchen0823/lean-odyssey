import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 6
Title "自然数中的相互整除"
Introduction "两种非负整数规格都能由另一种规格整包组成。管理员怀疑这实际上是同一种规格。\n\n这次 a、b 的类型是 Nat，不是 Int。自然数的整除关系具有反对称性：两个方向的整除同时成立就能推出相等。"

Statement (a b : Nat) (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  Hint "查找 `Nat.dvd_antisymm` 的签名。它需要哪两个方向的整除证明？"
  Hint (hidden := true) "`exact Nat.dvd_antisymm hab hba`。"
  exact Nat.dvd_antisymm hab hba

Conclusion "自然数的相互整除足以判定相等，零也包含在这个结论中。下一关换回整数，看看负数是否改变结论。"

/-- 两个自然数相互整除时相等。 -/
TheoremDoc Nat.dvd_antisymm as "Nat.dvd_antisymm" in "素因数与整除"
NewTheorem Nat.dvd_antisymm
