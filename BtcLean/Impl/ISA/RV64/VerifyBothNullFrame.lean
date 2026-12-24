import BtcLean.Impl.ISA.RV64.VerifyZeroKeySigTrace
import BtcLean.Impl.ISA.RV64.VerifyNullResultFrame

/-!
  # The empty-key caller after the signature helper

  The optional copy can contain two null headers. Preserve both that
  copy and the witness cursors through the helper's nested frames.

  Checked claims:
  * A returned decision preserves the saved registers, guard,
    conditional stack copy and witness view.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {m heap : Memory} {s u : State} {right : List UInt8} {flags : Flags} {a first : State}
open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {final : State} {ok empty : Bool}

/-- Keeping the saved registers, backup and canary leaves the return state
of the original locking script available to the interpreter. -/
theorem ZeroKeyReturnState.after (caller : ZeroKeyReturnState flags right s m)
    (size : right.length ≤ 520)
    (inner : Verify.Keeps (child sp) 1624 1744 m heap)
    (outer : Verify.Keeps sp 600 720 m heap)
    (bit : readLE heap (sp + 8) 8 = readLE m (sp + 8) 8)
    (header : KeepsRegion m heap (sp + 80) 24)
    (store : KeepsRegion m heap backup 3072)
    (cell : readLE heap (coreRV64EvalScriptBase + 0x6bba48) 8 =
      readLE m (coreRV64EvalScriptBase + 0x6bba48) 8)
    (guard : readLE heap 0x6028 8 = readLE m 0x6028 8) :
    ZeroKeyReturnState flags right s heap := by
  obtain ⟨saved, entered, before⟩ := caller.inner
  exact ⟨caller.call, ⟨saved, entered, before.trans inner⟩, caller.outer.after outer,
    bit.trans caller.bit, caller.copy.after size header store, cell.trans caller.cell,
    guard.trans caller.key⟩

/-- Returning the decision retains the saved registers, optional pair,
canary and witness cursors at the original locking call. -/
theorem ZeroKeyReturnState.onResult (caller : ZeroKeyReturnState flags right s first.mem)
    (size : right.length ≤ 520)
    (view : WitnessView permissions first.mem 0x4900 empty)
    (same : KeyHash.FullReads first.mem u.mem)
    (back : KeyHash.HelperReturned ok first u final) :
    ZeroKeyReturnState flags right s final.mem ∧
      WitnessView permissions final.mem 0x4900 empty := by
  have keep : ∀ {a : Word} {n : Nat},
      DisjointRead 0x7000 1632 a n → DisjointRead signatureBuffer 784 a n →
      DisjointRead (child sp + 202) 1 a n → readLE final.mem a n = readLE first.mem a n := by
    intro a n gap buf byte
    rw [back.mem, KeyHash.decisionMemory, byte.read_store]
    exact same _ _ gap buf
  refine ⟨caller.after size ?_ ?_ ?_ ?_ ?_ ?_ ?_, view.1, view.2.1, ?_⟩
  · intro off lo hi
    apply keep
    all_goals apply away
    all_goals simp only [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide,
      signatureBuffer, BitVec.reduceToNat]
    all_goals omega
  · intro off _ hi
    apply keep
    all_goals simpa [word] using
      (show DisjointRead _ _ sp 720 from away (by decide)).field off.toNat 8 hi
  · exact keep (away (by decide)) (away (by decide)) (away (by decide))
  · intro i n hi
    apply keep
    all_goals exact (show DisjointRead _ _ (sp + 80) 24 from away (by decide)).field i n hi
  · intro i n hi
    apply keep
    all_goals exact (show DisjointRead _ _ backup 3072 from away (by decide)).field i n hi
  · exact keep (away (by decide)) (away (by decide)) (away (by decide))
  · exact keep (away (by decide)) (away (by decide)) (away (by decide))
  rw [keep (a := 0x4900) (n := 8) (away (by decide)) (away (by decide)) (away (by decide)),
    keep (a := 0x4900 + 8) (n := 8) (away (by decide)) (away (by decide)) (away (by decide))]
  exact view.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
