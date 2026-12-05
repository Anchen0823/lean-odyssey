import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 1
Title "最大公约数首先是公因数"
Introduction "矿洞准备为两批物资 a、b 设计统一的包装规格。档案员提出最大公约数 `Nat.gcd a b` 作为候选。\n\n在讨论它为何是最大之前，先验证它确实是两批物资的公因数。目标是两个整除命题的合取，分别对应左右两个输入。"

Statement (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  Hint "目标需要两份整除证明。分别找出 `Nat.gcd_dvd_left` 和 `Nat.gcd_dvd_right` 所给出的结论。"
  Hint (hidden := true) "用 `⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩` 将两份证据组合起来。"
  exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩

Conclusion "最大公约数首先必须同时整除两个输入。接下来将从另一个方向说明，任意公因数都必须整除它。"

/-- 最大公约数整除左侧输入。 -/
TheoremDoc Nat.gcd_dvd_left as "Nat.gcd_dvd_left" in "自然数与整除"
/-- 最大公约数整除右侧输入。 -/
TheoremDoc Nat.gcd_dvd_right as "Nat.gcd_dvd_right" in "自然数与整除"
NewTheorem Nat.gcd_dvd_left Nat.gcd_dvd_right
/-- 自然数最大公约数；Nat.gcd 0 0 等于零。 -/
DefinitionDoc Nat.gcd as "Nat.gcd" in "自然数与整除"
NewDefinition Nat.gcd
