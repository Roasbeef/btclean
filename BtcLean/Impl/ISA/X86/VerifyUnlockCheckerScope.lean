import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerShape

/-!
  # The checker memory footprints

  A rejected key shape needs only the seven checker spills. Once
  the checker copies the signature, the verifier can also use the
  nested call frames and the fresh payload. Ordinary serialization
  extends the lower bound while retaining the earlier saved fields.

  Checked claims:
  * After each path, the helper can reload every surviving live
    word at or above its frame and outside its own mutable slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

variable {m heap : Memory}

/-- The optional relation records the extra steps between checker
entry and return when the signature is copied. -/
abbrev CheckerCopy := Option (State → State → Prop)

/-- The ordinary serializer can also use 4008 bytes immediately
below the 0x27000 base of the verifier's frame. -/
abbrev CheckerGap (deep : Bool) (width : Nat) (a : Word) (k : Nat) : Prop :=
  DisjointRead (if deep then 0x26058 else 0x27000) ((if deep then 4008 else 0) + width) a k

/-- Either layout excludes the full verifier frame. -/
theorem CheckerGap.base {deep : Bool} {width k : Nat} {a : Word}
    (gap : CheckerGap deep width a k) : DisjointRead 0x27000 width a k := by
  cases deep with
  | false => simpa [CheckerGap] using gap
  | true => exact gap.storeField 4008 width (by simp)

/-- The entire checker and builder frame lies inside either
active call area. -/
theorem ScratchGap.builder {deep : Bool} {a : Word} {k : Nat}
    (gap : ScratchGap deep a k) : CheckerGap deep 1328 a k := by
  cases deep with
  | false => exact gap.storeField 2632 1328 (by decide)
  | true => exact gap.storeField 0 5336 (by decide)

/-- The early path leaves exactly the spills. A copying path
preserves live reads outside the nested area below the guard. -/
def CheckerChanges (copy : CheckerCopy) (entry : State) (heap : Memory)
    (deep : Bool := false) : Prop :=
  match copy with
  | none => heap = checkerSaves entry
  | some _ => ∀ a k, Span live a k → CheckerGap deep 1176 a k →
      readLE heap a k = readLE (checkerSaves entry) a k

/-- The early branch keeps the original scanner interval. The
later branch extends the scratch area but stops at the same slot. -/
def AfterBuilder (copy : CheckerCopy) (m heap : Memory) (deep : Bool := false) : Prop :=
  match copy with
  | none => Scan.Framed m heap findScratch 368
  | some _ => ∀ a k, Span live a k → CheckerGap deep 1328 a k →
      readLE heap a k = readLE m a k

/-- Either footprint allows a read of a live span outside the
scratch space below the first saved helper word. -/
theorem AfterBuilder.read {copy : CheckerCopy} {deep : Bool}
    (h : AfterBuilder copy m heap deep)
    (a : Word) (k : Nat) (area : Span live a k) (gap : CheckerGap deep 1328 a k) :
    readLE heap a k = readLE m a k := by
  cases copy with
  | none => exact h _ _ ((CheckerGap.base gap).storeField 960 368 (by decide))
  | some _ => exact h _ _ area gap

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
