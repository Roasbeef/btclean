import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes
import BtcLean.Impl.ISA.RV64.Chain.SanityState

/-!
  # The errors of checkBlockSanity in btcd on RV64

  The function formats a message for each failed check, copies a RuleError to
  the heap and returns it. Each theorem here is about the code of one error.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code at `at_` returns a RuleError from checkBlockSanity. -/
def BlockError (G : Program) (S : Given) (c : SanityCall) (at_ : Word) : Prop :=
  ∀ {more : List (Word × Nat)} {q : Nat → Word} {heap : Memory},
    SanityState G S c more (4 * G.fee) q heap → Leads G.p G.lib ⟨at_, q, heap⟩
      (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost fun q _ =>
        q 10 = ruleErrorTable)

variable {G : Program} {S : Given} {c : SanityCall}

set_option maxRecDepth 65536 in
/-- The block has no transactions. -/
theorem blockError_none (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x2f4bc6#64 := by
  rintro more q heap ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The first transaction is not a coinbase. -/
theorem blockError_first (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x2f4aa8#64 := by
  rintro more q heap ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The block is too big. -/
theorem blockError_size (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x2f4ae0#64 := by
  rintro more q heap ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  have limits : Within S.I (0x5d0870#64, 1192) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5d0870#64, 1192) := gl.limitsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5d0870#64, 1192)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The block has too many transactions. -/
theorem blockError_count (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x2f4b52#64 := by
  rintro more q heap ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  have limits : Within S.I (0x5d0870#64, 1192) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5d0870#64, 1192) := gl.limitsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5d0870#64, 1192)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- A later transaction is a coinbase. -/
theorem blockError_later (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x2f4c7c#64 := by
  rintro more q heap ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- There are too many signature operations. -/
theorem blockError_sigOps (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x2f4f6e#64 := by
  rintro more q heap ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  have limits : Within S.I (0x5d0870#64, 1192) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5d0870#64, 1192) := gl.limitsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5d0870#64, 1192)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
