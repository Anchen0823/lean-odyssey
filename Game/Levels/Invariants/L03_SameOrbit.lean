import Game.Metadata

World "Invariants"
Level 3
Title "同样的初值与更新"
Introduction "证明由同一个更新函数产生、起点相同的两个序列始终一致。\n\n相关练习：[一步一次的累积](../invariants/2)。"

Statement (F u v : Nat → Nat) (h0 : u 0 = v 0) (hu : ∀ k, u (k + 1) = F (u k)) (hv : ∀ k, v (k + 1) = F (v k)) (n : Nat) : u n = v n := by
  Hint "更新函数同时作用于等式的两边。输入 `induction n`。"
  Hint (hidden := true) "利用 hv k 的反向等式，在最后一步从 F (v k) 返回 v (k+1)。"
  induction n with
  | zero =>
    Hint (strict := true) "对照左栏与目标。`h0` 的类型正好是要交出的结论。输入 `exact h0`。"
    exact h0
  | succ k ih =>
    Hint (strict := true) "这一步可用 `Eq.trans`。将 x = y 与 y = z 串成 x = z。"
    Hint (strict := true) (hidden := true) "输入 `exact Eq.trans (hu {k}) (Eq.trans (congrArg F {ih}) (Eq.symm (hv {k})))`。"
    exact Eq.trans (hu k) (Eq.trans (congrArg F ih) (Eq.symm (hv k)))

Conclusion "确定的更新规则和初值唯一决定轨道。"
