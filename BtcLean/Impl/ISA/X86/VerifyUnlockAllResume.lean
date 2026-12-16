import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyAllReach

/-!
  # The checker after ordinary signature hashing

  Serialization can write below the verifier's own frame. Both
  layouts retain the same active helper, caller and original arguments.
  The checked return starts at the reached final hash guard.

  Checked claims:
  * The ordinary digest return supplies every input to verifier entry.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open Eval.LegacyHash

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch}

/-- The ordinary serializer supplies the active operands and the
checked epilogue required by the common verifier continuation. -/
theorem LegacyAllReturn.resume
    (h : LegacyAllReturn tx i input coin hash signature key size ptr address array choices
      v u t d ctor back call s r y) (bound : signature.length ≤ 520) :
    LegacyHashReturn tx i coin hash signature key ptr address array 1 v u t d y (some r) := by
  let _ := Core.Legacy.caller tx i coin
  refine ⟨h.version.decision, h.restored, h.changes, ?_, h.shorter, h.keyBytes, h.digest⟩
  apply (h.version.decision.memory size bound).belowWriter _ size bound
  intro a n gap
  exact h.changes a n (gap.storeField 0 4944 (by decide))
    (gap.storeField 5080 32 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
