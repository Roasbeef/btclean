import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.RV64.Chain.VoteTables

/-!
  # What the median time of a block needs

  btcd compares the start and the end of a vote with the median time past of a block. It
  makes a new block node for that, which needs the libraries and the constants of the
  header checks.

  Checked claims:
  * `VoteLibs.more`: they are still there when a part of the run has more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open Go

/-- The libraries and the constants for the times of a vote. -/
structure VoteLibs (G : Program) (S : Given) (V : IndexView) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The package `math/big`. -/
  big : BigLibrary G
  /-- The arithmetic of `math/big`. -/
  math : BigArithmetic G
  /-- The hash of a header. -/
  hashes : HashLibrary G
  /-- The maps of the block index. -/
  lib : IndexLibrary G V
  /-- The sort functions. -/
  sort : SortLibrary G
  /-- The types. -/
  types : BtcdTypes S
  /-- The method tables of the header checks. -/
  tables : BtcdTables G S
  /-- The variables. -/
  globals : BtcdGlobals G S
  /-- The method tables of the vote. -/
  votes : VoteTables G S

variable {G : Program} {S S' : Given} {V : IndexView}

/-- More inputs keep the libraries. -/
theorem VoteLibs.more (h : VoteLibs G S V) (e : Extends S S') : VoteLibs G S' V :=
  { h with
    types := ⟨e.constant h.types.bigInt, e.constant h.types.word, e.constant h.types.limb,
      e.constant h.types.ruleError, e.constant h.types.hash, e.constant h.types.time,
      e.constant h.types.int64, e.constant h.types.blockNode⟩
    tables := ⟨e.table h.tables.medianTime, e.table h.tables.blockNode, e.table h.tables.chain,
      e.table h.tables.billionInverse⟩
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

end BtcLean.Impl.ISA.RV64.Chain
