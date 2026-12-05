import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 5
Title "补全与并集交换"
Introduction "两批位置记录分别来自 s 和 t。绘图师可以先合并再补全，也可以将两批分别补全后合并。\n\n并集中的成员只需要来自其中一批。由于像与原像都保持并集，这两种处理流程应当得到同一个集合。"

Statement {α β : Type*} (f : α → β) (s t : Set α) : fiberHull f (s ∪ t)=fiberHull f s ∪ fiberHull f t := by
  Hint "展开 fiberHull，分别识别像与原像的并集公式。"
  Hint (hidden := true) "`simp only [fiberHull,Set.image_union,Set.preimage_union]`。"
  simp only [fiberHull,Set.image_union,Set.preimage_union]

Conclusion "补全与并集交换：只要任意一批记录提供相同观测的见证，就足以将该位置纳入补全。"

/-- 像保持并集。 -/
TheoremDoc Set.image_union as "Set.image_union" in "集合与划分"

/-- 原像保持并集。 -/
TheoremDoc Set.preimage_union as "Set.preimage_union" in "集合与划分"
NewTheorem Set.image_union Set.preimage_union
