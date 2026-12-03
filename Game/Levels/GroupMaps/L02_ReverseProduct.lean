import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 2
Title "乘积取逆的次序"
Introduction "跟踪两个因子取逆后的位置，在一般群中保留乘法顺序。\n\n相关练习：[单位元的像](../groupmaps/1)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) : f ((x * y)⁻¹) = (f y)⁻¹ * (f x)⁻¹ := by
  Hint "先求 f (x * y) 的逆，再展开乘积的逆。输入 `rw [map_inv, map_mul, mul_inv_rev]`。"
  Hint (hidden := true) "map_inv、map_mul 和 mul_inv_rev 可以逐层改写目标。"
  rw [map_inv, map_mul, mul_inv_rev]

Conclusion "一般群的乘法未必交换。取逆会翻转因子顺序。"

/-- 同态将乘积变为像的乘积，并保持次序。 -/
TheoremDoc map_mul as "map_mul" in "群同态"

/-- 同态将逆元变为像的逆元。 -/
TheoremDoc map_inv as "map_inv" in "群同态"

/-- 乘积的逆等于逆序相乘的两个逆元。 -/
TheoremDoc mul_inv_rev as "mul_inv_rev" in "群同态"
NewTheorem map_mul map_inv mul_inv_rev
