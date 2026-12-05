import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 1
Title "最大公约数首先是公因数"
Introduction "验证最大公约数同时整除两个输入。\n\n相关练习：[自然数中的相互整除](../divisibility/6)。"

Statement (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  Hint "合取的两侧分别对应 gcd 的左、右参数。"
  Hint (hidden := true) "字段名字中的 left 与 right 指向被整除的那个输入。 输入 `exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩`。"
  exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩

Conclusion "公因数性质提供了两个方向固定的整除事实。"

/-- 最大公约数整除左侧输入。 -/
TheoremDoc Nat.gcd_dvd_left as "Nat.gcd_dvd_left" in "自然数与整除"
/-- 最大公约数整除右侧输入。 -/
TheoremDoc Nat.gcd_dvd_right as "Nat.gcd_dvd_right" in "自然数与整除"
NewTheorem Nat.gcd_dvd_left Nat.gcd_dvd_right
/-- 自然数最大公约数；Nat.gcd 0 0 等于零。 -/
DefinitionDoc Nat.gcd as "Nat.gcd" in "自然数与整除"
NewDefinition Nat.gcd
