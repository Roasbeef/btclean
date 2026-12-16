import SailExecuteKeyShaReply

/-!
  # The paired RIPEMD-160 wrapper and initialized receiver

  The linked wrapper reserves its own frame and saves both
  continuations. Its Write call points at the copy made during
  the preceding Hash160 segment.

  Checked claims:
  * Each checked wrapper instruction retires in Sail.
  * The receiver is initialized and the exact SHA-256 output
    is readable at the linked method entry.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior)
open PushFixture (ram ordinary below)
open EngineWitness (separate)
open EngineWitness.KeyHash (RipemdAt)
open EngineWitness.KeyHash (methodBase WriteCall)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {m : Memory} {sig : List UInt8} {signature key : Script.Token} {s t u w : State}
  {input : TxIn} {back a : State}

/-- Fetches for this segment can only come from the RIPEMD-160 wrapper. -/
abbrev ripemdText : Permissions :=
  withinText ram btcdRV64Ripemd160Base btcdRV64Ripemd160.size

/-- Every decodable halfword of the RIPEMD-160 wrapper agrees with Sail. -/
theorem ripemdFetches :
    everyHalfword btcdRV64Ripemd160 0 (btcdRV64Ripemd160.size / 2) = true := by
  decide +kernel

/-- The paired wrapper reaches the initialized Write request on
the same copied bytes and preserves the two saved continuations. -/
structure Writing (key : Script.Token) (t w : State) : Prop where
  /-- The actual linked Write call has the computed SHA-256 argument. -/
  call : WriteCall key t w
  /-- Only the wrapper supplies the instruction bytes. -/
  narrow : CheckedTrace ripemdText t w
  /-- Sail agrees with every local instruction through the call. -/
  sail : Relation.ReflTransGen
    (PairedIn ram (singleImageFamily btcdRV64Ripemd160Base btcdRV64Ripemd160)) t w

/-- Starting from the copied digest, the linked wrapper reaches
Write with a fresh receiver and its original input slice. -/
theorem toWrite (run : RipemdAt m sig signature key u back t) :
    ∃ w, Writing key t w := by
  obtain ⟨_, call, _, code, guard⟩ := run
  have image := code.wrapper
  obtain ⟨w, path, pc, link, sp, g, obj, src, len, cap, mem, init⟩ :=
    Execute.invokeWrite (s := t) (sp := methodBase) (p := ripemdText)
      image.1 (restricted image.2.1)
      (EngineWitness.outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (EngineWitness.writable (by decide) (by decide)) (by decide) call.stack
      (by rw [call.thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [guard]; decide) call.pc
  have effect : Framed t.mem w.mem methodBase 208 := by
    rw [mem]
    exact Execute.beforeWrite_framed _ _ _ _
  obtain ⟨saved, outer, spill⟩ :=
    Execute.beforeWrite_saved t.mem methodBase (t.regs 1) (t.regs 10)
  have sail := oneSegment ripemdFetches ordinary image.2.1 image.1 path (by rw [pc]; decide)
  refine ⟨w, ⟨path.mono (textAllowed _ _), pc, link, sp, g.trans call.thread, obj, ?_,
    ⟨len.trans call.len, cap.trans call.cap⟩, init, ?_, ?_, ?_, ?_, ?_, effect⟩, path, sail⟩
  · rw [src, call.ptr, call.stack]
    rfl
  · rw [src]
    exact call.access
  · intro j hj
    have gap : DisjointRead methodBase 208 (t.regs 10) 32 := by
      rw [call.ptr, call.stack]
      exact separate (by decide) (by decide) (by decide)
    rw [src]
    exact (effect.byte gap (hj.trans_le (Sha256.sha256_length key.data).le)).trans
      (call.digest j hj)
  · rw [sp, mem, saved, call.link]
  · rw [mem, outer]
    have prior := call.outer
    rw [call.stack] at prior
    exact prior
  rw [mem, spill, src]

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ripemdFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.toWrite

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
