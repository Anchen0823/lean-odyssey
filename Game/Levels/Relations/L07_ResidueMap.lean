import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 7
Title "后继运算能否作用在余数类上"
Introduction "检查同类输入经过同一运算后，输出是否仍属同类。"

Statement (x y : Nat) (h : x % 2 = y % 2) : (x + 1) % 2 = (y + 1) % 2 := by
  Hint "可以先对每个加数取余，再对和取余。"
  Hint (hidden := true) "按顺序用 Nat.add_mod 改写两侧，再用 h 替换余数。"
  rw [Nat.add_mod x 1 2, Nat.add_mod y 1 2, h]

Conclusion "运算保持代表元之间的等价关系，才可在余数类上良好定义。"

/-- 把和的余数改写为两个余数相加后再取余。 -/
TheoremDoc Nat.add_mod as "Nat.add_mod" in "函数与等价"
NewTheorem Nat.add_mod
