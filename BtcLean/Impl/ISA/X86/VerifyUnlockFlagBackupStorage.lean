import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBoth

/-!
  # The separate, fully owned P2SH backup on x86-64

  The copied array owns two nonempty data vectors. Its protection
  covers the active interpreter stack, earlier caller storage and
  the service counter. Chronological array order is signature first.

  Checked claims:
  * The two outputs form a two-item stack with capacity two.
  * Both payloads are separate from the array and from one another.
  * Verifier frame writes preserve the copied array and both items.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (withItems withRegion Contents Owned restrictFresh)
open GetOp (UserPermit)

variable {signature key : List UInt8} {address : Word} {m out : Memory}

/-- The saved array owns its two slots and both copies beyond
the storage reserved for the original stack. -/
def Stored (m : Memory) (signature key : List UInt8) : Prop :=
  Eval.Payload.Appended permissions (occupied vector) m vector 2
    [(buffer false, signature), (buffer true, key)]

private theorem afterHeader (second : Bool) {x : Word}
    (active : withRegion (occupied vector) vector 48 x) : occupied (buffer second) x :=
  active.elim (fun h => h.imp_left fun lt => lt_of_lt_of_le lt (by cases second <;> decide))
    (afterVector second)

/-- The two populated slots and their fresh allocations satisfy the
same ownership predicate as the main interpreter stack. -/
theorem Both.stored (h : Both ptr address signature key t u)
    (first : signature.length ≤ 520) (last : key.length ≤ 520)
    (sigPos : 0 < signature.length) (keyPos : 0 < key.length) : Stored u.mem signature key := by
  obtain ⟨_, _, _, _, _, left, right⟩ := h
  have sigItem := right.done.2.first first left.done.1.item
  have keyItem := right.done.1.item
  have array : StackCopy.DataAllocation (withItems (occupied vector) []) permissions vector 48 := by
    rw [StackItems.withItems_nil]
    exact vectorFresh
  have start : Owned (occupied vector) (UserPermit permissions.readable)
      (UserPermit permissions.writable) [] := .nil
  obtain ⟨own, slots⟩ := start.appendWithArray (ptr := buffer false) sigPos array (by
    rw [StackItems.withItems_nil]
    exact restrictFresh (bufferFresh false first) fun _ => afterHeader false)
  have rest := own.appendWithArray (ptr := buffer true) keyPos slots (by
    apply restrictFresh (bufferFresh true last)
    rintro x ((old | ⟨p, member, byte⟩) | area)
    · exact afterHeader true (.inl old)
    · obtain rfl := List.mem_singleton.mp member
      exact afterFirst first byte
    exact afterVector true area)
  refine ⟨?_, rest⟩
  intro i hi
  have le : i < 2 := hi
  interval_cases i
  · exact sigItem
  exact keyItem

/-- Any verifier write confined to live caller memory leaves
both new slots and their separately allocated data intact. -/
theorem Stored.after {a : Word} (h : Stored m signature key)
    (span : Span live a n) (writes : Scan.Framed m out a n) : Stored out signature key := by
  obtain ⟨contents, own, slots⟩ := h
  have low := initial span
  refine ⟨contents.after (StackItems.headersOfReads ?_) (own.protectedReads ?_), own, slots⟩
  · intro i k hi
    exact writes _ _ ((slots.apart (StackItems.prior _ low)).flip.field i k hi)
  exact fun _ _ _ gap => writes _ _ (gap _ _ low)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
