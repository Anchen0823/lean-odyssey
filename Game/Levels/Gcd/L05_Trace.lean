import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 5
Title "走完一次辗转相除"
Introduction "档案员给出两批物资，数量是 105 与 252。你要用连续的取余步骤核验最大公约数，而不是直接交出计算结果。\n\n新工具 `calc` 可以把一连串等式写在一起，每行都要提供相邻两步之间的证明。直到一项变为零，再结束递推。"

Statement : Nat.gcd 105 252 = 21 := by
  Hint "先计算 252 % 105，再计算 105 % 42。每次都把余数放到下一对参数的首位。"
  Hint (hidden := true) "等式链依次经过 `Nat.gcd 42 105`、`Nat.gcd 21 42`、`Nat.gcd 0 21`；前三步使用 `Nat.gcd_rec`，最后一步按定义化简。"
  calc
    Nat.gcd 105 252 = Nat.gcd 42 105 := Nat.gcd_rec 105 252
    _ = Nat.gcd 21 42 := Nat.gcd_rec 42 105
    _ = Nat.gcd 0 21 := Nat.gcd_rec 21 42
    _ = 21 := rfl

Conclusion "辗转相除的每一步都保持 gcd，最后一个非零余数为 21。`calc` 将可核验的计算轨迹与数学证明结合起来。"

/-- calc 书写相邻端点一致的分步等式。每一行说明一种合法变换。 -/
TacticDoc «calc»
NewTactic «calc»
