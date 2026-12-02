import Game.Levels.BinaryCoding.L04_RecoverHigh
import Game.Levels.BinaryCoding.L03_RecoverLowBit
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 9
Title "挑战：同宽记录不会有碰撞"
Introduction "两个位串具有相同长度和相同解码值。证明它们逐位完全相同。"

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

Conclusion "同宽条件不可省略，空串与只含一个零的位串都解码为零。"

/-- 同时化简目标和局部假设，用已知的等式消去不可能的列表分支。 -/
TacticDoc simp_all
NewTactic simp_all
