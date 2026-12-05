import Game.Levels.BinaryCoding.L04_RecoverHigh
import Game.Levels.BinaryCoding.L03_RecoverLowBit
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 9
Title "挑战：同宽记录不会有碰撞"
Introduction "两个位串具有相同长度和相同解码值。证明它们逐位完全相同。\n\n`simp_all` 同时化简局部假设和当前目标。例如同一个布尔值被假设既等于 true 又等于 false 时，化简可以关闭这个分支。\n\n值相同之外还有同宽条件。结论是列表相等，包含每一位及其位置。 需要回看相关练习时，可打开[拼接两个低位优先字段](../binarycoding/7)。"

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
