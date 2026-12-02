import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

namespace OdysseyBits

/-- 从低位到高位读取一个有限位串，空串的值为零。 -/
def readBits : List Bool → ℕ
  | [] => 0
  | b :: tail => Nat.bit b (readBits tail)

end OdysseyBits
