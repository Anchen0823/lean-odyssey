import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 5
Title "共轭仍落在核中"
Introduction "守门人先执行 g，再执行一个核中的操作 k，最后执行 g⁻¹。即使原系统的操作不交换，这次组合能否仍然不留痕迹？\n\n这是共轭。不要交换因子的位置；把 f k 改成 1 后，外面的 f g 与它的逆才能相消。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (g k : G) (hk : k ∈ f.ker) : g * k * g⁻¹ ∈ f.ker := by
  Hint "将目标转为 `f (g * k * g⁻¹) = 1`。从左到右展开两层乘积及逆元。"
  Hint (hidden := true) "用 `map_mul`、`map_inv` 和 `MonoidHom.mem_ker.mp hk` 改写，再以 `mul_one`、`mul_inv_cancel` 消去剩余因子。"
  apply MonoidHom.mem_ker.mpr
  rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk, mul_one, mul_inv_cancel]

Conclusion "核不仅是子群，还对任意群元素的共轭封闭。这种额外性质称为正规性，为构造商群提供基础。"

/-- 右乘单位元返回原元素。 -/
TheoremDoc mul_one as "mul_one" in "群同态"

/-- 一个元素右乘自己的逆元等于单位元。 -/
TheoremDoc mul_inv_cancel as "mul_inv_cancel" in "群同态"
NewTheorem mul_one mul_inv_cancel
