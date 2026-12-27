import BtcLean.Impl.ISA.RV64.Chain.PeriodSite
import BtcLean.Impl.ISA.RV64.Chain.StepLibs
import BtcLean.Impl.ISA.RV64.Chain.VoteSite
import BtcLean.Impl.ISA.RV64.Chain.VoteCode
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.WindowAt

/-!
  # What btcd's loop over the periods relies on

  These facts do not change during the run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The inputs of the run that started with the registers `r`. -/
structure PeriodFacts (G : Program) (S : Given) (V : IndexView) (J : PeriodSite)
    (r : Nat → Word) : Prop where
  /-- The index of the chain. -/
  site : VoteSite G S V J.T J.b J.i J.f J.n
  /-- The parameters of the fork. -/
  fork : ForkAt G S J.d J.b J.F
  /-- The parameters of the network. -/
  window : WindowAt G S J.b J.period J.threshold
  /-- A period has more than one block. -/
  two : 2 ≤ J.period
  /-- The blocks. -/
  nodes : ChainAt G S J.a J.chain
  /-- They fill the periods. -/
  len : J.chain.length = J.count * J.period
  /-- There is a limit for the number of periods. -/
  few : J.count < 2 ^ 24
  /-- The heights are small. -/
  low : J.chain.length < 2 ^ 31
  /-- The index knows the blocks. -/
  known : ∀ l x t, J.chain = l ++ x :: t → J.T x.hash = x :: t
  /-- The cell with the map can be read. -/
  shown : Shown G.p.readable 8 (r 14, 8)
  /-- No function changes it. -/
  own : Within S.I (r 14, 8)
  /-- The map. -/
  map : readLE S.start (r 14) 8 = J.p
  /-- The spill area of the caller. -/
  spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551416#64, 200)
  /-- It meets no other range. -/
  away : Away (r 2 + 18446744073709551416#64, 200)
    [(r 2 + 8#64, 40), (J.i + 40#64, 4), (r 13, 16)]
  /-- The spill area does not. -/
  away₁ : Away (r 2 + 8#64, 40) [(J.i + 40#64, 4), (r 13, 16)]
  /-- The lock of the index does not. -/
  away₂ : Away (J.i + 40#64, 4) [(r 13, 16)]
  /-- The goroutine. -/
  thread : r 27 = G.thread
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0

end BtcLean.Impl.ISA.RV64.Chain
