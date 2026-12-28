import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.X86.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.QuietMove
import BtcLean.Impl.ISA.X86.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.X86.Chain.VoteTables

/-!
  # What the questions about a soft fork need on x86-64

  Checked claims:
  * `VoteLibs.more`: it is all still there when a part of the run has more inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64.Go (Given IndexView Extends)
open Go

/-- The library functions and the constants. -/
structure VoteLibs (G : Program) (S : Given) (V : IndexView) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- `wbMove` leaves the frame of its caller alone. -/
  quiet : QuietMove G
  /-- The arithmetic library. -/
  big : BigLibrary G
  /-- The arithmetic of big integers. -/
  math : BigArithmetic G
  /-- The hash functions. -/
  hashes : HashLibrary G
  /-- The maps of the block index. -/
  lib : IndexLibrary G V
  /-- The sort functions. -/
  sort : SortLibrary G
  /-- The types of new objects. -/
  types : BtcdTypes S
  /-- The method tables of the block chain. -/
  tables : BtcdTables G S
  /-- The global variables. -/
  globals : BtcdGlobals G S
  /-- The constants of the soft fork code. -/
  votes : VoteTables G S

variable {G : Program} {S S' : Given} {V : IndexView}

/-- More inputs keep all of it. -/
theorem VoteLibs.more (h : VoteLibs G S V) (e : Extends S S') : VoteLibs G S' V :=
  { h with
    types := ⟨e.constant h.types.bigInt, e.constant h.types.word, e.constant h.types.limb,
      e.constant h.types.ruleError, e.constant h.types.hash, e.constant h.types.time,
      e.constant h.types.int64, e.constant h.types.blockNode⟩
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
    votes := h.votes.more e }

end BtcLean.Impl.ISA.X86.Chain
