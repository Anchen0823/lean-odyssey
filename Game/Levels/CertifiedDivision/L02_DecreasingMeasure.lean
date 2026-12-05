import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 2
Title "递归调用严格下降"
Introduction "工程师需要证明扣减过程不会无限进行。在递归分支中，输入满足 d≤n，并且 d>0。\n\n要调用自身计算 n−d 的商余数，必须先证明新的自然数输入严格小于旧输入。这是良基递归的下降条件，而不只是程序看起来每次都在减小。"

Statement (n d : ℕ) (hd : 0<d) (step : d≤n) : n-d<n := by
  Hint "由 hd 和 step 得到 n>0，并确认自然数减法没有因为 d>n 而截断。"
  Hint (hidden := true) "使用 `omega` 从这些自然数不等式推出 n-d<n。"
  omega

Conclusion "严格下降的自然数度量保证递归不能无限调用。正除数条件是关键：若 d=0，扣减就不会改变输入。"

/-- 从正数中减去一个正数会严格减小。 -/
TheoremDoc Nat.sub_lt as "Nat.sub_lt" in "强归纳与商余算法"
NewTheorem Nat.sub_lt
