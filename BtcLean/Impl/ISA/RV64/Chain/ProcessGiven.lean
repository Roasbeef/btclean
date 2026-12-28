import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdProcessRV64
import BtcLean.Impl.ISA.RV64.Chain.BestGiven
import BtcLean.Impl.ISA.RV64.Chain.GivenMore
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinView
import BtcLean.Impl.ISA.RV64.Chain.SanityMore

/-!
  # The inputs of btcd's ProcessBlock

  The BlockChain has no checkpoints. This is so on the regression test network, on signet, and on
  the other networks with the option `--nocheckpoints`.

  Checked claims:
  * `ProcessGiven.more`: all of this holds with more inputs, too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The inputs of ProcessBlock. The BlockChain is at `b`, its index at `i` and the view of the
best chain at `v`. The clock at `d` shows one of the `times`. The methods `View` and `Update` of
the database start at `g` and `w`. -/
structure ProcessGiven (G : Program) (V : IndexView) (C : CoinView) (S : Given)
    (b i v d g w : Word) (Z : SetView) (times : Nat → Prop) : Prop where
  /-- The inputs for the best chain. -/
  best : BestGiven G V S b i v g w
  /-- The inputs of checkBlockSanity. -/
  sanity : SanityLibs G S Z d times
  /-- The clock. -/
  clock : ClockAt G S b d times
  /-- The parameters of the proof of work. -/
  net : NetworkAt G S b C.pow
  /-- The type of the closure that asks the database. -/
  query : Constant S btcdRV64QueryClosureTypeBase btcdRV64QueryClosureType
  /-- The type of the closure that saves a block. -/
  save : Constant S btcdRV64StoreClosureTypeBase btcdRV64StoreClosureType
  /-- The method `Tracef` of the logger. -/
  trace : ∃ t o f, LogMethod G S 0xa87720#64 112#64 t o f
  /-- Its method `Debugf`. -/
  debug : ∃ t o f, Logger G S 0xa87720#64 t o f
  /-- The pointers to the two maps of the orphan pool can be read. -/
  maps : Shown G.p.readable 8 (b + 216#64, 16)
  /-- No function changes them. -/
  mapsOwn : Within S.I (b + 216#64, 16)
  /-- The number of the checkpoints can be read. -/
  points : Shown G.p.readable 8 (b + 8#64, 8)
  /-- No function changes it. -/
  pointsOwn : Within S.I (b + 8#64, 8)
  /-- There are no checkpoints. -/
  none : readLE S.start (b + 8#64) 8 = 0#64

variable {G : Program} {V : IndexView} {C : CoinView} {S S' : Given} {b i v d g w : Word}
  {Z : SetView} {times : Nat → Prop}

/-- All of this holds with more inputs, too. -/
theorem ProcessGiven.more (h : ProcessGiven G V C S b i v d g w Z times) (e : Extends S S') :
    ProcessGiven G V C S' b i v d g w Z times where
  best := h.best.more e
  sanity := h.sanity.more e
  clock := e.clock h.clock
  net := e.network h.net
  query := e.constant h.query
  save := e.constant h.save
  trace := h.trace.imp fun _ => .imp fun _ => .imp fun _ => e.logger
  debug := h.debug.imp fun _ => .imp fun _ => .imp fun _ => e.logger
  maps := h.maps
  mapsOwn := e.within h.mapsOwn
  points := h.points
  pointsOwn := e.within h.pointsOwn
  none := (e.read h.pointsOwn).trans h.none

end BtcLean.Impl.ISA.RV64.Chain
