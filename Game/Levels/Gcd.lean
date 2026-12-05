import Game.Levels.Gcd.L01_Common
import Game.Levels.Gcd.L02_Universal
import Game.Levels.Gcd.L03_Characterize
import Game.Levels.Gcd.L04_Remainder
import Game.Levels.Gcd.L05_Trace
import Game.Levels.Gcd.L06_Shift
import Game.Levels.Gcd.L07_NoCommon
import Game.Levels.Gcd.L08_CancelFactor

World "Gcd"
Title "最大公约数与欧几里得算法"
Introduction "矿洞的两批矿石需要分成大小相同的包，且不能留下余量。你要找到能够同时整除两批数量的最大规格。\n\n用公因数刻画最大公约数，理解辗转相除怎样保持它，再练习用互素条件消去乘积里的因子。"
Conclusion "分装方案得到证明。最大公约数与互素性不仅能解决分组问题，也会在同余和素因数分解中反复出现。"
