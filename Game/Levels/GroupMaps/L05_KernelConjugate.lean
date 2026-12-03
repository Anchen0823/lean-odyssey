import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 5
Title "共轭仍落在核中"
Introduction "在非交换乘积的中间消去核元素的像，得到正规性的具体形式。\n\n相关练习：[核对乘法封闭](../groupmaps/4)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (g k : G) (hk : k ∈ f.ker) : g * k * g⁻¹ ∈ f.ker := by
  Hint "保持 g 与 g⁻¹ 的顺序。只需要把 f k 变成 1。输入 `apply MonoidHom.mem_ker.mpr`。"
  Hint (hidden := true) "展开两次 map_mul，并用 map_inv 计算右端的逆元。"
  apply MonoidHom.mem_ker.mpr
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk, mul_one, mul_inv_cancel]`。"
  rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk, mul_one, mul_inv_cancel]

Conclusion "对任意 g 的共轭都封闭，这是核具有的额外性质。"

/-- 右乘单位元返回原元素。 -/
TheoremDoc mul_one as "mul_one" in "群同态"

/-- 一个元素右乘自己的逆元等于单位元。 -/
TheoremDoc mul_inv_cancel as "mul_inv_cancel" in "群同态"
NewTheorem mul_one mul_inv_cancel
