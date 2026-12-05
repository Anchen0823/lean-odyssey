import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 4
Title "核对乘法封闭"
Introduction "两项操作 x、y 都不会在新系统中留下痕迹。工程师想验证连续执行这两项操作，是否仍然没有效果。\n\n将核的成员条件改写为像等于单位元，再利用同态保持乘法的性质。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) (hx : x ∈ f.ker) (hy : y ∈ f.ker) : x * y ∈ f.ker := by
  Hint "用 `apply MonoidHom.mem_ker.mpr` 把目标换成像等于 1，再用 `.mp` 从 hx、hy 取出各自的等式。"
  Hint (hidden := true) "依次改写 `map_mul`、两个像等于 1 的等式，再用 `one_mul` 化简；也可查看 f.ker 的 `mul_mem`。"
  apply MonoidHom.mem_ker.mpr
  rw [map_mul, MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hy, one_mul]

Conclusion "两个核元素的乘积仍属于核。用子群封闭性可以直接证明这一点，而展开像的等式则解释了为什么封闭。"

/-- 左乘单位元返回原元素。 -/
TheoremDoc one_mul as "one_mul" in "群同态"
NewTheorem one_mul
