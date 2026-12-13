import BtcLean.Impl.ISA.Rejected

/-!
  # Keeping a boxed error live across a Go write barrier

  The string and the box come from the two earlier runtime calls.
  Both allocations are outside the memory those calls preserved.
  The later barrier must preserve both allocations as well as all
  live fields of the receiver.

  Checked claims:
  * Applying the same store to both heaps preserves matching bytes.
  * A barrier that keeps the receiver, box and string preserves the
    failure result and its exact message.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)

/-- The reservation must preserve the box and its referenced string. -/
def ErrorLive (guard : Word → Prop) (m : Memory) (obj : Word) : Prop :=
  Span guard obj 24 ∧ Span guard (readLE m (obj + 8) 8) (readLE m (obj + 16) 8).toNat

variable {guard protect readable : Word → Prop} {m out prior heap : Memory}
  {tok obj tab : Word} {msg : List (BitVec 8)}

/-- Applying identical stores preserves equality at all protected bytes. -/
theorem Keeps.store (same : Keeps guard m out) (n : Nat) (a v : Word) :
    Keeps guard (storeLE n m a v) (storeLE n out a v) := by
  intro b hb
  simp only [storeLE, same b hb]

/-- Keeping the box and the string it points to preserves the error code,
description header and all message bytes. -/
theorem PackedError.kept (value : PackedError protect readable m obj msg)
    (live : ErrorLive guard m obj) (keep : Keeps guard m out) :
    PackedError protect readable out obj msg := by
  obtain ⟨ptr, len, box, string, fields, contents⟩ := value
  obtain ⟨covered, data⟩ := live
  rw [fields.2.1, fields.2.2] at data
  have code := covered.field 0 8 (by decide)
  rw [show obj + BitVec.ofNat 64 0 = obj from BitVec.add_zero _] at code
  refine ⟨ptr, len, box, string,
    ⟨(keep.read code).trans fields.1,
      (keep.read (covered.field 8 8 (by decide))).trans fields.2.1,
      (keep.read (covered.field 16 8 (by decide))).trans fields.2.2⟩, ?_⟩
  rw [← contents, stringBytes, stringBytes]
  congr 1
  funext i
  exact keep _ (data.2 i.val i.isLt)

/-- If reservation writes miss the receiver and both allocations, the
failure fields and the exact message agree with ordinary publication. -/
theorem Attempted.reject_kept (advanced : Attempted tok prior heap)
    (same : SameReceiver tok heap m) (safe : Span protect tok 88)
    (result : PackedError protect readable m obj msg)
    (valid : tab ≠ 0) (receiver : Span guard tok 88) (live : ErrorLive guard m obj)
    (keep : Keeps guard (setError m tok tab obj) out) :
    Rejected protect readable prior out tok tab msg := by
  have installed := has_error m tok tab obj valid
  have baseline := advanced.reject same safe result rfl installed
  have packed := result.publish safe tab
  have bytes : ErrorLive guard (setError m tok tab obj) obj := by
    obtain ⟨ptr, len, box, _, _, _⟩ := result
    have frame := setError_framed m tok tab obj
    have gap := box.apart safe
    unfold ErrorLive
    rw [frame (obj + 8) 8 (gap.field 8 8 (by decide)),
      frame (obj + 16) 8 (gap.field 16 8 (by decide))]
    exact live
  refine ⟨?_, obj, ?_, packed.kept bytes keep⟩
  · unfold Attempted
    have field (off : Word) (n : Nat) (fit : off.toNat + n ≤ 88) :
        readLE out (tok + off) n = readLE (setError m tok tab obj) (tok + off) n := by
      apply keep.read
      have ok := receiver.field off.toNat n fit
      simpa using ok
    rw [field 32 4 (by decide), field 28 4 (by decide), field 40 8 (by decide),
      field 48 8 (by decide), field 56 8 (by decide), field 64 8 (by decide)]
    exact baseline.1
  · exact ⟨(keep.read (receiver.field 72 8 (by decide))).trans installed.1, valid,
      (keep.read (receiver.field 80 8 (by decide))).trans installed.2.2⟩

end BtcLean.Impl.ISA.Tokenizer
