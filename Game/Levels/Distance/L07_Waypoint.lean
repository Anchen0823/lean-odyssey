import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 7
Title "经过中间点"
Introduction "船从 x 经中转点 y 到达 z。调度员知道两段距离的上界，却没有直接测量 x 与 z 之间的距离。\n\n三角不等式说明直达距离不会超过经过 y 的两段距离之和。把这条关系写成中间事实，再利用两段已有的上界。"

Statement (x y z r s : ℝ) (hxy : |x - y| ≤ r) (hyz : |y - z| ≤ s) : |x - z| ≤ r + s := by
  Hint "目标缺少一个中间上界。先写出 `|x - z| ≤ |x - y| + |y - z|`。"
  Hint (hidden := true) "`have route := abs_sub_le x y z` 得到三角不等式，再用 `le_trans route (add_le_add hxy hyz)`。"
  have route := abs_sub_le x y z
  exact le_trans route (add_le_add hxy hyz)

Conclusion "借助中转点即可控制总距离。这种先引入中间点、再分配误差预算的方法，将成为极限和连续性证明的重要技巧。"

/-- 三点距离的三角不等式，第二个参数是中间点。 -/
TheoremDoc abs_sub_le as "abs_sub_le" in "绝对值与距离"
NewTheorem abs_sub_le
