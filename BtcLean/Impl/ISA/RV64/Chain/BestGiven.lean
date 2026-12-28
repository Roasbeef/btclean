import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Database
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.SaveSite
import BtcLean.Impl.ISA.RV64.Chain.Go.StoreSite
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes

/-!
  # The constants and the BlockChain object for full blocks in btcd

  A function that saves a block makes new objects. For the functions that it calls later, these
  objects are inputs, too. So all facts about the inputs have to stay true with more inputs.

  Checked claims:
  * `BestGiven.more`: they stay true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go

/-- The constants of the binary for a full block. The BlockChain at `b` has the block index `i`
and the view `v`. The methods `View` and `Update` of its database start at `g` and `w`. -/
structure BestGiven (G : Program) (V : IndexView) (S : Given) (b i v g w : Word) : Prop where
  /-- The types of the objects. -/
  types : BtcdTypes S
  /-- The types for a reorganization. -/
  switches : SwitchTypes S
  /-- The types of the arguments of log lines. -/
  logs : LogTypes S
  /-- The type of a list. -/
  list : Constant S btcdRV64ListTypeBase btcdRV64ListType
  /-- The type of a list element. -/
  element : Constant S btcdRV64ElementTypeBase btcdRV64ElementType
  /-- The type of the closure in `flushToDB`. -/
  closure : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType
  /-- The type of a spent coin. -/
  output : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType
  /-- The logger. -/
  logger : ∃ t o f, InfoLogger G S 0xa87720#64 t o f
  /-- The database of the block index. -/
  database : ∃ d, Database G V S i d
  /-- The index and the view. -/
  site : BestSite G S b i v
  /-- The method `View` of the database. -/
  store : StoreSite G S b g
  /-- Its method `Update`. -/
  save : SaveSite G S b w
  /-- The object can be read. -/
  first : Shown G.p.readable 1 (b, 1)
  /-- The pointer to the coin cache can be read. -/
  cache : Shown G.p.readable 8 (b + 184#64, 8)
  /-- No function changes it. -/
  cacheOwn : Within S.I (b + 184#64, 8)

variable {G : Program} {V : IndexView} {S S' : Given} {b i v g w : Word}

/-- They stay true with more inputs. -/
theorem BestGiven.more (h : BestGiven G V S b i v g w) (e : Extends S S') :
    BestGiven G V S' b i v g w where
  types := ⟨e.constant h.types.bigInt, e.constant h.types.word, e.constant h.types.limb,
    e.constant h.types.ruleError, e.constant h.types.hash, e.constant h.types.time,
    e.constant h.types.int64, e.constant h.types.blockNode⟩
  switches := ⟨e.constant h.switches.block, e.constant h.switches.spent,
    e.constant h.switches.error, e.constant h.switches.load, e.constant h.switches.undo,
    e.constant h.switches.view⟩
  logs := ⟨e.constant h.logs.one, e.constant h.logs.two, e.constant h.logs.three⟩
  list := e.constant h.list
  element := e.constant h.element
  closure := e.constant h.closure
  output := e.constant h.output
  logger := h.logger.imp fun _ => .imp fun _ => .imp fun _ => e.logger
  database := h.database.imp fun _ => e.database
  site := { h.site with
    own := e.within h.site.own
    index := (e.read (h.site.own.part (by region))).trans h.site.index
    view := (e.read (h.site.own.part (by region))).trans h.site.view }
  store := by
    have table : readLE S'.start (b + 32#64) 8 = readLE S.start (b + 32#64) 8 :=
      e.read (h.store.own.part (by region))
    have params := e.read h.store.params'
    exact {
      shown := h.store.shown
      own := e.within h.store.own
      shown' := by rw [table]; exact h.store.shown'
      own' := by rw [table]; exact e.within h.store.own'
      method := by rw [table, e.read h.store.own']; exact h.store.method
      even := h.store.even
      params := h.store.params
      params' := e.within h.store.params'
      challenge := by rw [params]; exact h.store.challenge
      challenge' := by rw [params]; exact e.within h.store.challenge'
      plain := by rw [params, e.read h.store.challenge']; exact h.store.plain }
  save := by
    have table : readLE S'.start (b + 32#64) 8 = readLE S.start (b + 32#64) 8 :=
      e.read (h.save.own.part (by region))
    exact {
      shown := h.save.shown
      own := e.within h.save.own
      shown' := by rw [table]; exact h.save.shown'
      own' := by rw [table]; exact e.within h.save.own'
      method := by rw [table, e.read h.save.own']; exact h.save.method
      even := h.save.even }
  first := h.first
  cache := h.cache
  cacheOwn := e.within h.cacheOwn

end BtcLean.Impl.ISA.RV64.Chain
