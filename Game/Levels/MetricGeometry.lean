import Game.Levels.MetricGeometry.L01_TriangleBudget
import Game.Levels.MetricGeometry.L02_DistanceToLandmark
import Game.Levels.MetricGeometry.L03_NestedRadii
import Game.Levels.MetricGeometry.L04_RoomInsideBall
import Game.Levels.MetricGeometry.L05_SeparatedBalls
import Game.Levels.MetricGeometry.L06_LipschitzComposition
import Game.Levels.MetricGeometry.L07_FixedPointUniqueness
import Game.Levels.MetricGeometry.L08_IteratedContraction
import Game.Levels.MetricGeometry.L09_BanachLimit

World "MetricGeometry"
Title "度量空间与压缩映射"
Introduction "分析之海的航线进入更一般的距离空间。导航仪反复修正位置，工程师希望证明修正会收敛到唯一的稳定状态。\n\n先练习开球的包含、分离和距离界，再研究压缩映射的迭代误差，区分不动点存在、唯一和收敛所需的条件。"
Conclusion "你能用距离界分析迭代过程。收敛并不只靠反复计算，还需要检查压缩性、完备性等数学条件。"
