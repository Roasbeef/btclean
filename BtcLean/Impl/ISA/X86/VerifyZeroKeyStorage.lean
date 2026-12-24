import BtcLean.Impl.ISA.X86.VerifyZeroKeyBoth
import BtcLean.Impl.ISA.X86.VerifyNullStorage

/-!
  # The saved signature and empty key

  The saved array owns its two headers. Only a nonempty signature
  has a separate copy, and the null key adds no storage.

  Checked claims:
  * Both saved slots reproduce the original unlocking items.
  * Verifier writes to caller memory leave the saved items intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh emptyTop)
open Eval.Payload.Initial (zeroKeyItems)
open GetOp (UserPermit)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The saved array has the signature below an empty key. -/
def ZeroKeyStored (m : Memory) (signature : List UInt8) : Prop :=
  Eval.Payload.Initial.Entries permissions (occupied vector) m vector 2
    (emptyTop (buffer false) signature)

/-- The first saved item survives the second iteration in either form. -/
theorem Kept.nullOrPayload (h : Kept true m out) (small : signature.length ≤ 520)
    (item : Output.Holds m vector (if signature = [] then 0 else buffer false)
      ((if signature = [] then 0 else buffer false) + word signature.length) signature) :
    Output.Holds out vector (if signature = [] then 0 else buffer false)
      ((if signature = [] then 0 else buffer false) + word signature.length) signature := by
  by_cases none : signature = []
  · subst none
    exact ⟨h.nullFirst item.1, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  rw [ite_eq_right none] at item ⊢
  exact h.first small item

/-- The completed loop owns both saved slots. A nonempty signature
uses the first payload allocation of the reserved region. -/
theorem ZeroKeyBoth.stored (h : ZeroKeyBoth signature t u) (size : signature.length ≤ 520) :
    ZeroKeyStored u.mem signature := by
  obtain ⟨_, _, _, _, _, left, right⟩ := h
  have item := (KeySaved.kept right).nullOrPayload size left.slot.item
  have array : StackCopy.DataAllocation (withItems (occupied vector) []) permissions vector 48 := by
    rw [StackItems.withItems_nil]
    exact vectorFresh
  refine ⟨?_, .emptyTop fun _ => restrictFresh (bufferFresh false size) fun _ held =>
      held.imp_left fun lt => lt_of_lt_of_le lt (by decide), ?_⟩
  · intro i hi
    have le : i < 2 := hi
    interval_cases i
    · exact item
    exact ⟨right.item, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [StackItems.withEmptyTop]
  by_cases none : signature = []
  · subst none
    rw [show withItems (occupied vector) [(buffer false, [])] = occupied vector by
      funext x; simp [withItems]]
    exact vectorFresh
  have start : StackItems.Owned (occupied vector) (UserPermit permissions.readable)
      (UserPermit permissions.writable) [] := .nil
  exact (start.appendWithArray (ptr := buffer false) (List.length_pos_iff.mpr none) array (by
    rw [StackItems.withItems_nil]
    exact restrictFresh (bufferFresh false size) fun _ held =>
      held.elim (fun h => h.imp_left fun lt => lt_of_lt_of_le lt (by decide))
        (afterVector false))).2

/-- Any verifier write confined to live caller memory leaves
both slots and the signature copy intact. -/
theorem ZeroKeyStored.after {a : Word} (h : ZeroKeyStored m signature)
    (span : Span live a n) (writes : Framed m out a n) : ZeroKeyStored out signature := by
  obtain ⟨contents, own, slots⟩ := h
  have low := initial span
  refine ⟨contents.after (StackItems.headersOfReads ?_) (own.protectedReads ?_), own, slots⟩
  · intro i k hi
    exact writes _ _ ((slots.apart (StackItems.prior _ low)).flip.field i k hi)
  exact fun _ _ _ gap => writes _ _ (gap _ _ low)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
