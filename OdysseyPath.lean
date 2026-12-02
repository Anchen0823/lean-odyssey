import Mathlib.Data.Nat.Basic

namespace OdysseyPath

/-- 选择若干不相邻位置的权重，保持原有顺序。 -/
inductive Feasible : List ℕ → List ℕ → Prop
  | empty : Feasible [] []
  | skip (x : ℕ) {xs chosen} (rest : Feasible xs chosen) : Feasible (x::xs) chosen
  | last (x : ℕ) : Feasible [x] [x]
  | take (x y : ℕ) {xs chosen} (rest : Feasible xs chosen) : Feasible (x::y::xs) (x::chosen)

/-- 按是否选取首位置分类的最优值规格。 -/
def optimum : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x::y::xs => max (optimum (y::xs)) (x+optimum xs)

/-- 一次递归同时保存当前后缀与再移一位后的两个分数。 -/
def scores : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let tail := scores xs
    (max tail.1 (x+tail.2),tail.1)

end OdysseyPath
