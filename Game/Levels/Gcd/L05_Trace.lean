import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 5
Title "走完一次辗转相除"
Introduction "在具体数字上逐步检查余数、下一对参数及停止状态。"

Statement : Nat.gcd 105 252 = 21 := by
  Hint "252 除以 105 后余 42；105 除以 42 后余 21。"
  Hint (hidden := true) "42 % 21 = 0，下一个状态为 gcd 0 21。"
  calc
    Nat.gcd 105 252 = Nat.gcd 42 105 := Nat.gcd_rec 105 252
    _ = Nat.gcd 21 42 := Nat.gcd_rec 42 105
    _ = Nat.gcd 0 21 := Nat.gcd_rec 21 42
    _ = 21 := rfl

Conclusion "最后一个非零余数给出答案，具体计算也与整除刻画一致。"

/-- calc 书写相邻端点一致的分步等式。每一行说明一种合法变换。 -/
TacticDoc «calc»
NewTactic «calc»
