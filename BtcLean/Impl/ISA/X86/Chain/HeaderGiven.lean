import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptLogs
import BtcLean.Impl.ISA.X86.Chain.BtcdCheckpoints
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.Inputs
import BtcLean.Impl.ISA.X86.Chain.LogTypes

/-!
  # What btcd's maybeAcceptBlockHeader needs to know about its chain on x86-64

  The function reads constants of the binary and fields of the BlockChain
  object. None of them changes during the run.

  Checked claims:
  * `Checkpoints.more` and `HeaderGiven.more`: all of this holds with more
    inputs, too.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Constant Extends Given HeaderSite IndexView NetworkAt VersionsAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Go

/-- The constants of the binary, and the BlockChain object at `b` with the block
index `i` and the view `v`. The two words that remember a checkpoint are `w₁` and
`w₂`. -/
structure HeaderGiven (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given)
    (b i v w₁ w₂ : Word) (times : Nat → Prop) (good : Nat → Hash256 → Bool)
    (last : Option Nat → Prop) : Prop where
  /-- The types of the objects. -/
  types : BtcdTypes S
  /-- The types of the arguments of log lines. -/
  logs : LogTypes S
  /-- The type of four such arguments. -/
  four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType
  /-- The type of a pointer to a node. -/
  pointer : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType
  /-- The type of the closure in `flushToDB`. -/
  closure : Constant S btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType
  /-- The tables of the interfaces. -/
  tables : BtcdTables G S
  /-- The global variables. -/
  globals : BtcdGlobals G S
  /-- The logger. -/
  logger : ∃ t o g f, Logger G S 0xfb1620#64 t o g ∧ InfoLogger G S 0xfb1620#64 t o f
  /-- The index and the view. -/
  places : HeaderSite G.base S b i v
  /-- The parameters of the network. -/
  net : NetworkAt G.base S b P.pow
  /-- The heights from which on old versions are invalid. -/
  versions : VersionsAt S (readLE S.start (b + 48#64) 8) P.version
  /-- The clock. -/
  clock : ∃ c, ClockAt G S b c times
  /-- The checkpoints. -/
  checks : Checkpoints G S b w₁ w₂ good last
  /-- The database. -/
  database : ∃ d, Database G V S i d

variable {G : Program} {V : IndexView} {P : HeaderChainParams} {S S' : Given}
  {b i v w₁ w₂ : Word} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop}

/-- The checkpoints of a chain with more inputs. -/
theorem Checkpoints.more (h : Checkpoints G S b w₁ w₂ good last) (e : Extends S S')
    (guard : Within S.I (G.thread + 16#64, 8)) : Checkpoints G S' b w₁ w₂ good last where
  own := h.own
  verify r f m fs n x code ready := h.verify r f m fs n x code (ready.forget e guard)
  find r f m fs code ready spill at_ word word' :=
    (h.find r f m fs code (ready.forget e guard) spill at_ word word').mono fun t back =>
      { back with
        out := by
          obtain ⟨none, c, reached, found⟩ := back.out
          refine ⟨none, c, reached, ?_⟩
          cases c with
          | none => exact found
          | some n => exact ⟨found.1, found.2.imp fun _ node => e.node node⟩ }

/-- All of this holds with more inputs, too. -/
theorem HeaderGiven.more (h : HeaderGiven G V P S b i v w₁ w₂ times good last) (e : Extends S S')
    (guard : Within S.I (G.thread + 16#64, 8)) :
    HeaderGiven G V P S' b i v w₁ w₂ times good last where
  types := ⟨e.constant h.types.bigInt, e.constant h.types.word, e.constant h.types.limb,
    e.constant h.types.ruleError, e.constant h.types.hash, e.constant h.types.time,
    e.constant h.types.int64, e.constant h.types.blockNode⟩
  logs := ⟨e.constant h.logs.one, e.constant h.logs.two, e.constant h.logs.three⟩
  four := e.constant h.four
  pointer := e.constant h.pointer
  closure := e.constant h.closure
  tables := ⟨e.table h.tables.medianTime, e.table h.tables.blockNode, e.table h.tables.chain⟩
  globals := {
    zone_shown := h.globals.zone_shown
    zone_own := e.within h.globals.zone_own
    zone := (e.read h.globals.zone_own).trans h.globals.zone
    one := by
      obtain ⟨a, d, len, cap, big⟩ := h.globals.one
      exact ⟨a, d, len, cap, e.global big⟩
    most := by
      obtain ⟨a, d, len, cap, big⟩ := h.globals.most
      exact ⟨a, d, len, cap, e.global big⟩ }
  logger := by
    obtain ⟨t, o, g, f, one, two⟩ := h.logger
    exact ⟨t, o, g, f, logger_more e one, logger_more e two⟩
  places := e.site h.places
  net := e.network h.net
  versions := by
    rw [e.read h.net.field]
    exact e.versions h.net.params h.versions
  clock := h.clock.imp fun _ clock => clock_more e clock
  checks := h.checks.more e guard
  database := h.database.imp fun _ => database_more e

end BtcLean.Impl.ISA.X86.Chain
