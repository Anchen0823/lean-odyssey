import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 2
Title "乘积取逆的次序"
Introduction "守门人按顺序执行 x、y 两项操作，之后需要撤销整个组合。撤销时必须逆着原来的顺序执行。\n\n一般群未必满足交换律。先把同态作用于逆元和乘积的结果展开，再利用乘积取逆的公式。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) : f ((x * y)⁻¹) = (f y)⁻¹ * (f x)⁻¹ := by
  Hint "先用 `map_inv` 把取逆移到 f 外，再用 `map_mul` 展开 f 的输入。"
  Hint (hidden := true) "`rw [map_inv, map_mul, mul_inv_rev]` 可以依次得到目标。"
  rw [map_inv, map_mul, mul_inv_rev]

Conclusion "在非交换群中，(xy)⁻¹ = y⁻¹x⁻¹，逆序至关重要。同态保持乘法的次序，却不会让本来不交换的操作变得可交换。"

/-- 同态将乘积变为像的乘积，并保持次序。 -/
TheoremDoc map_mul as "map_mul" in "群同态"

/-- 同态将逆元变为像的逆元。 -/
TheoremDoc map_inv as "map_inv" in "群同态"

/-- 乘积的逆等于逆序相乘的两个逆元。 -/
TheoremDoc mul_inv_rev as "mul_inv_rev" in "群同态"
NewTheorem map_mul map_inv mul_inv_rev
