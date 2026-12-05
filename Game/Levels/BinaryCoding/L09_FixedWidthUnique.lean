import Game.Levels.BinaryCoding.L04_RecoverHigh
import Game.Levels.BinaryCoding.L03_RecoverLowBit
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 9
Title "挑战：同宽记录不会有碰撞"
Introduction "最后要核验通信协议的无碰撞要求。两条位串 a、b 长度相同，且解码后的自然数也相同。\n\n这是独立综合挑战。请证明这两条列表完全相等，而不只是它们对应的整数相等。"

Statement (a b : List Bool) (len : a.length=b.length) (value : readBits a=readBits b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      change Nat.bit x (readBits xs)=Nat.bit y (readBits ys) at value
      have low := OdysseyBinary.low x y _ _ value
      have high := OdysseyBinary.high x y _ _ value
      have tails := ih ys (by simpa using len) high
      rw [low,tails]

Conclusion "可以逐层恢复最低位和高位值，再利用剩余列表的同宽条件归纳。同宽不可省略：空串和单个零位都解码为零，却是不同的列表。"

/-- 同时化简目标和局部假设，用已知的等式消去不可能的列表分支。 -/
TacticDoc simp_all
NewTactic simp_all
