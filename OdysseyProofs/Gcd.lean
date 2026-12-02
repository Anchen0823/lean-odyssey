import Mathlib.Data.Nat.GCD.Basic

namespace OdysseyTest.Gcd

/-- 最大公约数首先是公因数 -/
theorem common (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  constructor
  · rw [Nat.gcd_comm]; exact Nat.gcd_dvd_right b a
  · rw [Nat.gcd_comm]; exact Nat.gcd_dvd_left b a

/-- 读出“最大”的含义 -/
theorem universal (d a b : Nat) : d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b := by
  exact Nat.dvd_gcd_iff

/-- 怎样证明候选数就是 gcd -/
theorem characterize (a b d : Nat) (ha : d ∣ a) (hb : d ∣ b) (greatest : ∀ c, c ∣ a → c ∣ b → c ∣ d) : d = Nat.gcd a b := by
  exact Nat.gcd_greatest ha hb greatest

/-- 取余的一步保留 gcd -/
theorem remainder (a b : Nat) : Nat.gcd (b % a) a = Nat.gcd a b := by
  conv_rhs => rw [Nat.gcd_rec a b]

/-- 走完一次辗转相除 -/
theorem trace  : Nat.gcd 105 252 = 21 := by
  decide

/-- 给一个输入加上整倍数 -/
theorem shift (a b k : Nat) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  rw [Nat.mul_comm k a]
  exact Nat.gcd_add_mul_left_right a b k

/-- 互素只允许公因数一 -/
theorem noCommon (a b d : Nat) (hab : Nat.Coprime a b) (ha : d ∣ a) (hb : d ∣ b) : d = 1 := by
  exact Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd ha hb : d ∣ 1)

/-- 挑战：消去互素因子 -/
theorem cancelFactor (a b c : Nat) (hab : Nat.Coprime a b) (h : a ∣ b * c) : a ∣ c := by
  exact hab.dvd_of_dvd_mul_right (by simpa only [Nat.mul_comm c b] using h)

end OdysseyTest.Gcd
