import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 8
Title "挑战：补全不总与交集交换"
Introduction "绘图师想把上一关关于并集的规律搬到交集上，却怀疑两种流程可能产生不同结果。\n\n这是独立反例挑战。题面限制输入为 Bool，输出为 Unit，请构造函数 f 和两个集合，使交集的补全不等于两个补全的交集。"

Statement : ∃ (f : Bool → Unit) (s t : Set Bool), fiberHull f (s ∩ t) ≠ fiberHull f s ∩ fiberHull f t := by
  refine ⟨fun _ => (),{false},{true},?_⟩
  intro equal
  have rhs : false ∈ fiberHull (fun _ : Bool => ()) {false} ∩ fiberHull (fun _ : Bool => ()) {true} := ⟨⟨false,rfl,rfl⟩,⟨true,rfl,rfl⟩⟩
  rw [← equal] at rhs
  obtain ⟨y,hy,_⟩ := rhs
  exact Bool.false_ne_true (hy.1.symm.trans hy.2)

Conclusion "常值观测把两个布尔输入合并进同一纤维。不同的单点集合可以分别补全到同一个大集合，但原集合的交为空，所以两种处理结果不同。"
