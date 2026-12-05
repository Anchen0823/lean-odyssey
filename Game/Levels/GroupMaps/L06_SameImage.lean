import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 6
Title "两个输入何时具有相同的像"
Introduction "把等像关系编码成单个元素的核成员条件。\n\n相关练习：[共轭仍落在核中](../groupmaps/5)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) : x / y ∈ f.ker ↔ f x = f y := by
  Hint "将 f (x / y) 改写成像的商，使用商为一的判据。输入 `rw [MonoidHom.mem_ker, map_div, div_eq_one]`。"
  Hint (hidden := true) "div_eq_one 把 u / v = 1 转成 u = v。"
  rw [MonoidHom.mem_ker, map_div, div_eq_one]

Conclusion "像相等时，两个输入可以相差一个核元素。"

/-- 两个元素的商属于核当且仅当像相同。 -/
TheoremDoc MonoidHom.div_mem_ker_iff as "MonoidHom.div_mem_ker_iff" in "群同态"

/-- 群同态保留商的顺序。 -/
TheoremDoc map_div as "map_div" in "群同态"

/-- 在群中，商等于单位元当且仅当分子与分母相等。 -/
TheoremDoc div_eq_one as "div_eq_one" in "群同态"
NewTheorem MonoidHom.div_mem_ker_iff map_div div_eq_one
