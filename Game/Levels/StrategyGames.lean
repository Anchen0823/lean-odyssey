import Game.Levels.StrategyGames.L01_CheckBothReplies
import Game.Levels.StrategyGames.L02_ChooseByObservation
import Game.Levels.StrategyGames.L03_CommitBeforeSeeing
import Game.Levels.StrategyGames.L04_AdaptiveOnly
import Game.Levels.StrategyGames.L05_RefuteOneRow
import Game.Levels.StrategyGames.L06_ConflictingCertificates
import Game.Levels.StrategyGames.L07_PackCounterstrategy
import Game.Levels.StrategyGames.L08_ParallelBoards
import Game.Levels.StrategyGames.L09_FiniteDeterminacy

World "StrategyGames"
Title "有限对局与量词策略"
Introduction "档案室设计了一场两回合的对局。双方都必须遵守规则，但先作选择与看到对方选择后再应答，可能带来完全不同的结果。\n\n把策略写成带量词的命题，练习构造统一选择、逐点应答与反策略，最后验证有限对局的胜负证书。"
Conclusion "你已能用量词表达真正的策略，而不是只找到一条可能的获胜路径。见证可以依赖哪些信息，由对局顺序决定。"
