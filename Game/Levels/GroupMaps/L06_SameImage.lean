import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 6
Title "两个输入何时具有相同的像"
Introduction "两项旧操作 x、y 被转换成完全相同的新操作。守门人希望用一个群元素来表示它们之间的差别。\n\n在乘法群中，使用商 x / y 表示这一差别。展开其核成员条件，再利用同态保持商以及商为单位元的判据。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) : x / y ∈ f.ker ↔ f x = f y := by
  Hint "先用 `MonoidHom.mem_ker` 展开左侧，再用 `map_div` 计算商的像。"
  Hint (hidden := true) "`div_eq_one` 将商等于 1 的条件改为两个元素相等，试用 `rw` 串起三个定理。"
  rw [MonoidHom.mem_ker, map_div, div_eq_one]

Conclusion "x / y 属于核当且仅当 f x = f y。这个等价关系把两个输入之间的比较化为一次核成员检查，也为判断单射做好了准备。"

/-- 两个元素的商属于核当且仅当像相同。 -/
TheoremDoc MonoidHom.div_mem_ker_iff as "MonoidHom.div_mem_ker_iff" in "群同态"

/-- 群同态保留商的顺序。 -/
TheoremDoc map_div as "map_div" in "群同态"

/-- 在群中，商等于单位元当且仅当分子与分母相等。 -/
TheoremDoc div_eq_one as "div_eq_one" in "群同态"
NewTheorem MonoidHom.div_mem_ker_iff map_div div_eq_one
