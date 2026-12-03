import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 5
Title "走完一次辗转相除"
Introduction "在具体数字上逐步检查余数、下一对参数及停止状态。\n\n`calc` 让你把等式按顺序连接起来。例如已有 `h : a = b`、`k : b = c`，第一段写 `calc a = b := h`，续行写 `_ = c := k`。下划线代表上一段的终点。\n\n相关练习：[取余的一步保留 gcd](../gcd/4)。"

Statement : Nat.gcd 105 252 = 21 := by
  Hint "252 除以 105 后余 42；105 除以 42 后余 21。"
  Hint (hidden := true) "42 % 21 = 0，下一个状态为 gcd 0 21。 这段等式链使用多行。在代码编辑模式中保留换行和缩进，输入：\n\n```lean\ncalc\n  Nat.gcd 105 252 = Nat.gcd 42 105 := Nat.gcd_rec 105 252\n  _ = Nat.gcd 21 42 := Nat.gcd_rec 42 105\n  _ = Nat.gcd 0 21 := Nat.gcd_rec 21 42\n  _ = 21 := rfl\n```"
  calc
    Nat.gcd 105 252 = Nat.gcd 42 105 := Nat.gcd_rec 105 252
    _ = Nat.gcd 21 42 := Nat.gcd_rec 42 105
    _ = Nat.gcd 0 21 := Nat.gcd_rec 21 42
    _ = 21 := rfl

Conclusion "最后一个非零余数给出答案，具体计算也与整除刻画一致。"

/-- calc 书写相邻端点一致的分步等式。每一行说明一种合法变换。 -/
TacticDoc «calc»
NewTactic «calc»
