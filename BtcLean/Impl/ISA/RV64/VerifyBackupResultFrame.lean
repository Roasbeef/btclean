import BtcLean.Impl.ISA.RV64.VerifyBackupReturnState
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReads

/-!
  # The RV64 interpreter keeps both enclosing return frames

  An admitted signature can overwrite the checker's scratch space, the
  signature copy and one interpreter byte. The saved registers begin
  above those writes. The backup occupies a separate allocation.

  Checked claims:
  * The original witness cursors and both save areas survive the check.
  * The flags and the distinct saved stack survive either Boolean reply.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

/-- Keeping the saved registers, backup and canary leaves the return state
of the original locking script available to the interpreter. -/
theorem ReturnState.after (caller : ReturnState flags left right s m)
    (small : left.length ≤ 520) (size : right.length ≤ 520)
    (inner : Verify.Keeps (child sp) 1624 1744 m heap)
    (outer : Verify.Keeps sp 600 720 m heap)
    (bit : readLE heap (sp + 8) 8 = readLE m (sp + 8) 8)
    (header : KeepsRegion m heap (sp + 80) 24)
    (store : KeepsRegion m heap backup 3072)
    (cell : readLE heap (coreRV64EvalScriptBase + 0x6bba48) 8 =
      readLE m (coreRV64EvalScriptBase + 0x6bba48) 8)
    (guard : readLE heap 0x6028 8 = readLE m 0x6028 8) :
    ReturnState flags left right s heap := by
  obtain ⟨saved, entered, before⟩ := caller.inner
  exact ⟨caller.call, ⟨saved, entered, before.trans inner⟩, caller.outer.after outer,
    bit.trans caller.bit, caller.copy.after small size header store, cell.trans caller.cell,
    guard.trans caller.key⟩

/-- Returning the decision retains the saved registers, optional pair,
canary and witness cursors at the original locking call. -/
theorem ReturnState.onResult (caller : ReturnState flags left right s first.mem)
    (small : left.length ≤ 520) (size : right.length ≤ 520)
    (view : WitnessView permissions first.mem 0x4900 empty)
    (same : KeyHash.FullReads first.mem u.mem)
    (back : KeyHash.HelperReturned ok first u final) :
    ReturnState flags left right s final.mem ∧ WitnessView permissions final.mem 0x4900 empty := by
  have keep : ∀ {a : Word} {n : Nat},
      DisjointRead 0x7000 1632 a n → DisjointRead signatureBuffer 784 a n →
      DisjointRead (child sp + 202) 1 a n → readLE final.mem a n = readLE first.mem a n := by
    intro a n gap buf byte
    rw [back.mem, KeyHash.decisionMemory, byte.read_store]
    exact same _ _ gap buf
  refine ⟨caller.after small size ?_ ?_ ?_ ?_ ?_ ?_ ?_, view.1, view.2.1, ?_⟩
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
