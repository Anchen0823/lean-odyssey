import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 8
Title "挑战：相邻整数的公因数"
Introduction "离开矿洞前，管理员交来两批数量相差一的矿石。如果某个整数 d 同时整除 a 和 a + 1，他希望知道 d 必须满足什么性质。\n\n这是本世界的独立挑战。请自行选择此前学过的整除规则，证明 d ∣ 1。"

Statement (d a : Int) (h : d ∣ a) (hs : d ∣ a + 1) : d ∣ 1 := by
  have e : (1 : Int) = (a + 1) - a := by ring
  rw [e]
  exact Int.dvd_sub hs h

Conclusion "两批数量相差一，所以每个公因数都必须整除 1。你把对倍数之差的理解迁移到了相邻整数，也为互素与最大公约数的学习做好了准备。"
