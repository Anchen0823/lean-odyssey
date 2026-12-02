import Mathlib.Data.Nat.Basic
namespace OdysseyDivision
/-- 反复从余量中扣除正除数，同时记录扣除次数和最后余量。 -/
def divide (d : ℕ) (hd : 0 < d) (n : ℕ) : ℕ × ℕ :=
  if h : n < d then (0,n) else
    let qr := divide d hd (n-d)
    (qr.1+1,qr.2)
termination_by n
decreasing_by omega
end OdysseyDivision
