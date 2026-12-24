import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReturned
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerScope

/-!
  # The live checker frame across copying and hashing

  The copy starts at the fifth payload, outside the live memory.
  The checker writes the key and vector header below its guard.
  SignatureHash uses a nested frame and a separate result buffer.
  Together these writes leave the caller's original spills intact.

  Checked claims:
  * The copied call preserves live reads outside the nested area.
  * The checked legacy return preserves the same reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- The caller can read its guard, saved words and link from the
same frame after signature transfer and the linked hash call. -/
theorem CopiedHashCall.saved [supplied : Core.CallerMemory (BitVec 64)]
    (h : CopiedHashCall hash signature key ptr address array method v u entry t)
    (good : Spend.HasKeyShape key)
    (a : Word) (k : Nat) (area : Span live a k) (gap : DisjointRead 0x27000 1176 a k) :
    readLE t.mem a k = readLE (checkerSaves entry) a k := by
  obtain ⟨_, _, _, _, _, copied, allocated, ready, move, called⟩ := h
  obtain ⟨_, checked, _, frame⟩ := copied.path
  obtain ⟨_, pushed, kept⟩ := move.frame
  have fit : key.length ≤ 65 := by
    by_contra bad
    exact Spend.badShape_of_length (by omega) (by omega) good
  have localKey : DisjointRead (checkerSP + 80) key.length a k :=
    gap.storeField 1104 key.length (by omega)
  rw [hashFrame called.call a k (gap.storeField 1000 56 (by decide)),
    kept.read (survivorSpan area), pushed a k (gap.storeField 1016 8 (by decide)),
    ready.writes a k (gap.storeField 1024 40 (by decide)),
    allocated.frame a k (gap.storeField 1016 48 (by decide)), frame a k localKey, checked.mem]

/-- The hash entry and the return buffer writes preserve live
reads outside the nested area below the saved checker words. -/
theorem LegacyHashReturn.saved
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (start : CopiedHashCall (supplied := Core.Legacy.caller tx i coin)
      hash signature key ptr address array method v u entry t)
    (good : Spend.HasKeyShape key)
    (a : Word) (k : Nat) (area : Span live a k) (gap : CheckerGap epilogue.isSome 1176 a k) :
    readLE y.mem a k = readLE (checkerSaves entry) a k := by
  let _ := Core.Legacy.caller tx i coin
  have base := CheckerGap.base gap
  have dst := base.storeField 1072 32 (by decide)
  have frame : readLE y.mem a k = readLE d.mem a k := by
    cases epilogue with
    | none => exact h.writes a k dst
    | some _ => exact h.writes a k (gap.storeField 0 4944 (by simp)) dst
  rw [frame, h.decision.choice.frame a k (base.storeField 208 792 (by decide))]
  exact start.saved good a k area base

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
