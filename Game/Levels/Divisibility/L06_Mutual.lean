import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 6
Title "自然数中的相互整除"
Introduction "在自然数中，用两个方向的整除关系判定相等。\n\n相关练习：[所有整数线性组合](../divisibility/5)。"

Statement (a b : Nat) (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  Hint "寻找整除关系的反对称性。输入 `exact Nat.dvd_antisymm hab hba`。"
  Hint (hidden := true) "Nat.dvd_antisymm 按前后两个方向接受参数。"
  exact Nat.dvd_antisymm hab hba

Conclusion "自然数的相互整除把两个数确定为相等，包括零的情形。"

/-- 两个自然数相互整除时相等。 -/
TheoremDoc Nat.dvd_antisymm as "Nat.dvd_antisymm" in "素因数与整除"
NewTheorem Nat.dvd_antisymm
