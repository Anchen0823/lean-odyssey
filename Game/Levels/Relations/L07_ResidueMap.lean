import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 7
Title "后继运算能否作用在余数类上"
Introduction "档案员将自然数按除以 2 的余数分成两类，想在分类后继续执行「增加一」的操作。\n\n如果 x、y 原本余数相同，那么 x + 1 与 y + 1 的余数也应相同。用加法取模公式说明：计算结果只依赖原来的余数，不依赖具体代表元。"

Statement (x y : Nat) (h : x % 2 = y % 2) : (x + 1) % 2 = (y + 1) % 2 := by
  Hint "`Nat.add_mod` 能把和的余数写成两个加数的余数之和再取余。分别对 x + 1 和 y + 1 使用它。"
  Hint (hidden := true) "试试 `rw [Nat.add_mod x 1 2, Nat.add_mod y 1 2, h]`，使两边使用相同的余数。"
  rw [Nat.add_mod x 1 2, Nat.add_mod y 1 2, h]

Conclusion "后继操作尊重奇偶分类，因此可以在这两个余数类上定义。以后研究商结构时，都要检查运算是否尊重代表元之间的等价关系。"

/-- 把和的余数改写为两个余数相加后再取余。 -/
TheoremDoc Nat.add_mod as "Nat.add_mod" in "函数与等价"
NewTheorem Nat.add_mod
