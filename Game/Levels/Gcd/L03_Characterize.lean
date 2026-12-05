import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 3
Title "怎样证明候选数就是 gcd"
Introduction "档案员找到一个候选规格 d，并保证它整除 a 和 b，而且每一个公因数都整除 d。现在需要证明这个候选就是最大公约数。\n\n目标是自然数相等。回想整除章节的反对称性：只要证明两个数相互整除，就不必直接计算它们的数值。"

Statement (a b d : Nat) (ha : d ∣ a) (hb : d ∣ b) (greatest : ∀ c, c ∣ a → c ∣ b → c ∣ d) : d = Nat.gcd a b := by
  Hint "`ha`、`hb` 能说明 d 整除 gcd。要得到反向整除，考虑在 greatest 中选择哪个公因数。"
  Hint (hidden := true) "将 c 选为 `Nat.gcd a b`，用 gcd 的两条公因数定理提供前提，再以 `Nat.dvd_antisymm` 合并两个方向。"
  exact Nat.dvd_antisymm (Nat.dvd_gcd ha hb) (greatest _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

Conclusion "公因数性质和整除意义下的最大性足以唯一确定 gcd。即使 a、b 都为零，这个刻画仍然成立。"
