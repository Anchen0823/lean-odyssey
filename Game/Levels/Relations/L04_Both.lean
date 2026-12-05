import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 4
Title "同时满足两种等价关系"
Introduction "仓库有两套分类标准 R 和 S。现在规定两件货物只有在两套标准下都属于同一类，才可以合并存档。\n\n新关系是 `fun x y => R x y ∧ S x y`。证明它具有三种等价性质时，每一步都要同时保留两套分类信息。"

Statement (α : Type) (R S : α → α → Prop) (hr : Equivalence R) (hs : Equivalence S) : Equivalence (fun x y => R x y ∧ S x y) := by
  Hint "展开 `Equivalence` 后，每个性质的结论都是一个合取。用 hr 证明 R 的部分，用 hs 证明 S 的部分。"
  Hint (hidden := true) "传递分支中，若两段假设名为 h、k，则可用 `hr.trans h.1 k.1` 与 `hs.trans h.2 k.2` 构造合取。"
  constructor
  · intro x
    exact ⟨hr.refl x, hs.refl x⟩
  · intro x y h
    exact ⟨hr.symm h.1, hs.symm h.2⟩
  · intro x y z h k
    exact ⟨hr.trans h.1 k.1, hs.trans h.2 k.2⟩

Conclusion "两个等价关系的交仍然是等价关系。加入一套额外分类标准会使类别更细，不会破坏自反、对称和传递。"
