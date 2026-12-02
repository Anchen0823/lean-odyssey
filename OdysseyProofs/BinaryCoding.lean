import OdysseyBits

open OdysseyBits

namespace OdysseyTest.BinaryCoding

/-- 在低位加零 -/
theorem attachZero (n : ℕ) : Nat.bit false n=2*n := by
  exact Nat.bit_false_apply n

/-- 读出奇数的最低位 -/
theorem attachOne (n : ℕ) : Nat.bit true n % 2=1 ∧ Nat.bit true n/2=n := by
  rw [Nat.bit_true_apply]
  constructor <;> omega

/-- 从整数相等恢复最低位 -/
theorem recoverLowBit (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : a=b := by
  cases a <;> cases b <;> simp_all <;> omega

/-- 从相等编码恢复其余位 -/
theorem recoverHigh (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : n=m := by
  calc
    n = Nat.bit a n/2 := (Nat.bit_div_two a n).symm
    _ = Nat.bit b m/2 := congrArg (fun z : ℕ => z/2) h
    _ = m := Nat.bit_div_two b m

/-- 解释低位优先的记录 -/
theorem codeThirteen : readBits [true,false,true,true]=13 := by
  decide

/-- k 位记录的最大范围 -/
theorem widthBound (bits : List Bool) : readBits bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b tail ih =>
    simp only [readBits,Nat.bit_val,List.length_cons,pow_succ]
    cases b <;> simp_all <;> omega

/-- 拼接两个低位优先字段 -/
theorem joinFields (low high : List Bool) : readBits (low++high)=readBits low+2^low.length*readBits high := by
  induction low with
  | nil => simp [readBits]
  | cons b tail ih =>
    cases b <;> simp [readBits,Nat.bit_false_apply,Nat.bit_true_apply,ih,pow_succ] <;> ring

/-- 挑战：恢复自然数的标准位表示 -/
theorem roundTrip (n : ℕ) : readBits n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => simp only [Nat.bits_append_bit n b h,readBits,ih]

/-- 挑战：同宽记录不会有碰撞 -/
theorem fixedWidthUnique (a b : List Bool) (len : a.length=b.length) (value : readBits a=readBits b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have eqbits : Nat.bit x (readBits xs)=Nat.bit y (readBits ys) := value
      obtain rfl := recoverLowBit x y _ _ eqbits
      have rest := recoverHigh x x _ _ eqbits
      exact congrArg (List.cons x) (ih _ (by simpa using len) rest)

end OdysseyTest.BinaryCoding
