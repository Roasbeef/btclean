import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # The errors of CheckTransactionSanity in btcd on RV64

  The function formats a message for each failed check, copies a RuleError to
  the heap and returns it. Each theorem here is about the code of one error.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code at `at_` returns a RuleError from CheckTransactionSanity. The
function was entered with the registers `r` and the memory `m`. -/
def TxError (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (cost : Nat)
    (at_ : Word) : Prop :=
  ∀ {q : Nat → Word} {heap : Memory}, Linked G.p BtcdJumpsRV64.image heap →
    Linked G.p BtcdSanityRV64.image heap →
    Now G S ⟨r 2, [(r 2 + 8#64, 8)], cost, m⟩ (r 2 + 18446744073709551032#64) G.deep
      [(r 2 + 18446744073709551032#64, 584), (r 2 + 8#64, 8)]
      [(r 2 + 18446744073709551032#64, 584), (r 2 + 8#64, 8)] [] (3 * G.fee) heap →
    readLE heap (r 2 + 18446744073709551032#64) 8 = r 1 →
    q 2 = r 2 + 18446744073709551032#64 → q 27 = G.thread →
    Leads G.p G.lib ⟨at_, q, heap⟩
      (Returned G ⟨btcdRV64TxSanityBase, r, m⟩ [(r 2 + 8#64, 8)] cost fun q _ =>
        q 10 = ruleErrorTable)

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {cost : Nat}

set_option maxRecDepth 65536 in
/-- The transaction has no inputs. -/
theorem txError_noInputs (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f96d4#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- The transaction has no outputs. -/
theorem txError_noOutputs (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f969a#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- The transaction is too big. -/
theorem txError_size (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f961c#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5e2ae8#64, 1200)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- An output has a negative value. -/
theorem txError_negative (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f98a6#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- The value of an output is too large. -/
theorem txError_value (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f9820#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5e2ae8#64, 1200)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- The sum of the values overflows. -/
theorem txError_overflow (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f97c4#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  have skirts := now.skirts
  go_hold limits
  go_run
  go_call rt.sprintf _ _ _ [(0x5e2ae8#64, 1200)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- The sum of the values is too large. -/
theorem txError_sum (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f973e#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5e2ae8#64, 1200)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- Two inputs spend the same output. -/
theorem txError_double (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f99cc#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- The script of a coinbase transaction has a wrong length. -/
theorem txError_script (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f9a9c#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e0838#64, 1008) := gl.scripts.own
  have limits' : Shown G.p.readable 8 (0x5e0838#64, 1008) := gl.scriptsShown
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5e0838#64, 1008)] 3 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- An input of another transaction refers to no output. -/
theorem txError_null (rt : Runtime G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551032#64, 584))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) :
    TxError G S r m cost 0x2f9b7c#64 := by
  intro q heap jumps code now back top thread
  have still := now.world.still
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

end BtcLean.Impl.ISA.RV64.Chain
