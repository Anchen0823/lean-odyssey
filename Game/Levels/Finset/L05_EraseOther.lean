import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 5
Title "另一个成员的去留"
Introduction "在已知 b 与 a 不同的条件下比较删除前后的成员关系。\n\n上一关从“同时成立”拆出两条证据，这次还要把证据装回去。若 `u : A` 且 `v : B`，`⟨u, v⟩` 就证明 `A ∧ B`，顺序由目标决定。输入尖括号时也可直接复制 `⟨ ⟩`。\n\n相关练习：[被删除的元素](../finset/4)。"

Statement (s : Finset ℕ) (a b : ℕ) (hne : b ≠ a) : b ∈ s.erase a ↔ b ∈ s := by
  Hint "正向提取合取的第二项，反向补上已知的不等条件。输入 `constructor`。"
  Hint (hidden := true) "反向需要把 hne 与成员证明打包为一对。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint "从 `Finset.mem_erase.mp {h}` 得到一对条件，目标 b ∈ s 是第二项。写成 `(Finset.mem_erase.mp {h}).2`，先算括号里的结果，再取第二项。输入 `exact (Finset.mem_erase.mp {h}).2`。"
    exact (Finset.mem_erase.mp h).2
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint "反方向要组装证据。先用 `⟨{hne}, {h}⟩` 配成一对，再用 Finset.mem_erase.mpr 得到成员关系。输入 `exact Finset.mem_erase.mpr ⟨{hne}, {h}⟩`。"
    exact Finset.mem_erase.mpr ⟨hne, h⟩

Conclusion "同一个库引理分别负责拆开和组装成员证明。"
