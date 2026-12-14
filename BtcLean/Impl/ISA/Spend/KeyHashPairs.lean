import BtcLean.Impl.ISA.Spend.KeyHashOperands

/-!
  # The four hash results at the linked callers

  Each interpreter produces the same computed digest. The
  two Go proofs also follow the locking push. The Core
  interpreters have the commitment at their current cursor.
  All four proofs use the actual operands in memory.

  Checked claims:
  * All four reached comparisons have the same two byte lists.
  * Each readback follows its own linked path, for all independent
    choices of the declared crypto scratch regions.

  The client comparison instructions and signature verdicts
  follow these endpoints.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer (word)
open Core.SequencePool (reader)
open RV64.EngineWitness (window)

variable {i count : Nat} {sig hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

open RV64.EngineWitness RV64.EngineWitness.KeyHash in
/-- The RV64 btcd caller returns to Step and pushes the commitment.
The four-item state has both specified byte ranges. -/
def RV64Pair (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  let m := DigestLayout.memory i count sig (payToPubKeyHashScript hash)
  HashThrough i count sig hash signature key fun c =>
    ∃ t z w, AfterPublication m i sig hash signature key c t ∧
      ReadyHash m i sig hash signature key t z ∧ PushedHash m i sig hash signature key z w ∧
      Operands w.mem (window 4) 0x9003 hash key

/-- The pair is read back from the same state that the RV64 push reached. -/
theorem rvPair (size : hash.length = 20)
    (run : RV64.EngineWitness.KeyHash.KeyHashPushed i count sig hash signature key) :
    RV64Pair i count sig hash signature key := by
  apply RV64.EngineWitness.KeyHash.HashThrough.continueWith run
  rintro _ _ _ _ ⟨t, z, w, returned, ready, pushed⟩
  exact ⟨t, z, w, returned, ready, pushed, rvGoOperands size pushed⟩

open X86.EngineWitness X86.EngineWitness.KeyHash in
/-- The x86-64 btcd return path and subsequent direct push
lead to the comparison operands in the same memory. -/
def X86Pair (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  let m := DigestLayout.memory i count sig (payToPubKeyHashScript hash)
  HashThrough i count sig hash signature key fun post =>
    ∃ t v out, HashBack post t ∧ X86.CheckedTrace permissions t v ∧
      PushedHash m sig hash signature key v out ∧ Operands out.mem (window 4) 0x9003 hash key

/-- The x86-64 readbacks use the state returned by the locking push. -/
theorem xPair (size : hash.length = 20)
    (run : X86.EngineWitness.KeyHash.KeyHashPushed i count sig hash signature key) :
    X86Pair i count sig hash signature key := by
  apply X86.EngineWitness.KeyHash.HashThrough.continueWith run
  rintro _ _ _ _ ⟨_, t, v, out, back, _, path, _, _, pushed⟩
  exact ⟨t, v, out, back, path, pushed, xGoOperands size pushed⟩

/-- The RV64 caller reads the SHA and RIPEMD result and the exact
commitment in the remaining locking program. -/
theorem rvCorePair (size : hash.length = 20)
    (run : RV64.VerifySplitFixture.KeyHash.HashThrough sig hash signature.data key.data
      (fun _ _ _ _ _ _ => True)) :
    RV64.VerifySplitFixture.KeyHash.HashThrough sig hash signature.data key.data
      (fun _ _ _ _ _ out => Operands out.mem (reader 20) 0x10003 hash key) := by
  apply run.continueWith
  intro _ _ _ _ _ _ done origin _
  exact coreOperands size done.2.2.1 (origin.rest size)

/-- The x86-64 Core caller has the same digest and commitment
in its returned vector and unread program. -/
theorem xCorePair (size : hash.length = 20)
    (run : X86.Verify.SequencePool.KeyHash.HashThrough sig hash signature.data key.data
      (fun _ _ _ _ _ _ => True)) :
    X86.Verify.SequencePool.KeyHash.HashThrough sig hash signature.data key.data
      (fun _ _ _ _ _ out => Operands out.mem (reader 20) 0x10003 hash key) := by
  apply X86.Verify.SequencePool.KeyHash.ShaThrough.continueWith run
  rintro _ _ _ _ _ _ _ _ _ ⟨back, writer, ready, writing, after⟩
  refine ⟨back, writer, ready, writing, fun third => ?_⟩
  obtain ⟨out, fin, written, step, last⟩ := after third
  refine ⟨out, fin, written, step, fun fourth => ?_⟩
  obtain ⟨result, returned, view, _⟩ := last fourth
  exact ⟨result, returned, view, coreOperands size view.digest view.rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
