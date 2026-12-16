import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerShape

/-!
  # The two checker memory footprints

  A rejected key shape needs only the seven checker spills. Once
  the checker copies the signature, the verifier can also use the
  nested call frames and the fresh payload. Record the extra path
  for that case and preserve the exact original claims otherwise.

  Checked claims:
  * After either path, the helper can reload every surviving live
    word at or above its frame and outside its own mutable slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

variable {m heap : Memory}

/-- The optional relation records the extra steps between checker
entry and return when the signature is copied. -/
abbrev CheckerCopy := Option (State → State → Prop)

/-- The early path leaves exactly the spills. A copying path
preserves live reads outside the nested area below the guard. -/
def CheckerChanges (copy : CheckerCopy) (entry : State) (heap : Memory) : Prop :=
  match copy with
  | none => heap = checkerSaves entry
  | some _ => ∀ a k, Span live a k → DisjointRead 0x7000 1176 a k →
      readLE heap a k = readLE (checkerSaves entry) a k

/-- The early branch keeps the original scanner interval. The
later branch extends the scratch area but stops at the same slot. -/
def AfterBuilder (copy : CheckerCopy) (m heap : Memory) : Prop :=
  match copy with
  | none => Scan.Framed m heap findScratch 368
  | some _ => ∀ a k, Span live a k → DisjointRead 0x7000 1328 a k →
      readLE heap a k = readLE m a k

/-- Either footprint allows a read of a live span outside the
scratch space below the first saved helper word. -/
theorem AfterBuilder.read {copy : CheckerCopy} (h : AfterBuilder copy m heap)
    (a : Word) (k : Nat) (area : Span live a k) (gap : DisjointRead 0x7000 1328 a k) :
    readLE heap a k = readLE m a k := by
  cases copy with
  | none => exact h _ _ (gap.storeField 960 368 (by decide))
  | some _ => exact h _ _ area gap

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
