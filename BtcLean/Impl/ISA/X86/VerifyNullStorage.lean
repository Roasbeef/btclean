import BtcLean.Impl.ISA.X86.VerifyNullBoth

/-!
  # The saved null signature and key on x86-64

  The copy owns the new header array and the independent key buffer.
  Its first header contains three null pointers. Caller writes preserve
  the entire pair.

  Checked claims:
  * The saved slot holds no allocated signature bytes.
  * The copied key has the same bytes and an independent allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open GetOp (UserPermit)

/-- The two saved slots have an occupied null vector and a separately backed key. -/
def NullStored (m : Memory) (key : List UInt8) : Prop :=
  Eval.Payload.Initial.Entries permissions (occupied vector) m vector 2
    [(0, []), (buffer true, key)]

/-- The key iteration preserves the previously cleared first header. -/
theorem Kept.nullFirst (h : Kept true m out) (item : Output.Header m vector 0 0 0) :
    Output.Header out vector 0 0 0 := by
  apply item.after
  intro i hi
  exact h _ _ ((headerLive true false).field i 8 hi)
    ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 1864#64) 8 vector 24).field i 8 hi)
    ((separate (by decide) (by decide) (by decide) :
      DisjointRead (cursor true) 24 vector 24).field i 8 hi)

/-- Both saved slots reflect the original arguments after the key copy. -/
theorem NullBoth.stored (h : NullBoth key t u) (pos : 0 < key.length) (last : key.length ≤ 520) :
    NullStored u.mem key := by
  obtain ⟨_, _, _, _, _, left, right⟩ := h
  have null := right.done.2.nullFirst left.item
  have array : StackCopy.DataAllocation (withItems (occupied vector) [(0, [])])
      permissions vector 48 := by
    rw [Eval.Payload.Initial.withZero]
    exact vectorFresh
  have start : Backed (occupied vector) (UserPermit permissions.readable)
      (UserPermit permissions.writable) [(0, [])] := .zero
  have rest := start.appendWithArray (ptr := buffer true) pos array (by
    rw [Eval.Payload.Initial.withZero]
    apply restrictFresh (bufferFresh true last)
    intro x hx
    exact hx.elim (fun h => h.imp_left fun lt => lt_of_lt_of_le lt (by decide))
      (afterVector true))
  refine ⟨?_, rest⟩
  intro i hi
  have le : i < 2 := hi
  interval_cases i
  · exact ⟨null, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  exact right.done.1.item

/-- Any verifier write confined to live caller memory leaves
both slots and the allocated key intact. -/
theorem NullStored.after {a : Word} (h : NullStored m key)
    (span : Span live a n) (writes : Scan.Framed m out a n) : NullStored out key := by
  obtain ⟨contents, own, slots⟩ := h
  have low := initial span
  refine ⟨contents.after (StackItems.headersOfReads ?_) (own.protectedReads ?_), own, slots⟩
  · intro i k hi
    exact writes _ _ ((slots.apart (StackItems.prior _ low)).flip.field i k hi)
  exact fun _ _ _ gap => writes _ _ (gap _ _ low)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
