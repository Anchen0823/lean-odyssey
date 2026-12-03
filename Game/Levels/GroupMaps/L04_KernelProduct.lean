import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 4
Title "核对乘法封闭"
Introduction "从两个已知成员的像出发，证明它们的乘积仍属于核。\n\n相关练习：[核的成员条件](../groupmaps/3)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) (hx : x ∈ f.ker) (hy : y ∈ f.ker) : x * y ∈ f.ker := by
  Hint "把 hx 和 hy 翻译成等式，再用 map_mul 展开目标。输入 `apply MonoidHom.mem_ker.mpr`。"
  Hint (hidden := true) "也可以直接使用子群 f.ker 的 mul_mem。"
  apply MonoidHom.mem_ker.mpr
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [map_mul, MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hy, one_mul]`。"
  rw [map_mul, MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hy, one_mul]

Conclusion "两个像都是单位元时，它们的乘积也等于单位元。"

/-- 左乘单位元返回原元素。 -/
TheoremDoc one_mul as "one_mul" in "群同态"
NewTheorem one_mul
