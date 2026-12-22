import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestLeave
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestOperands

/-!
  # The regular digest reaches the original flagged checker

  Connect the serializer to the two Finalize requests and the Write
  between them. The actual last reply supplies the guard and the
  restored checker reads its 32 bytes through the returned pointer.

  Checked claims:
  * The selected input supplies the complete digest at the original checker return.
  * The transaction, input and spent amount survive every service reply.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open Core.Legacy (image transaction BodyAt)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s message r y : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {w : LegacyScratch} {size : hash.length = 20}

/-- The serializer and all three service replies lead to the very
epilogue that returns to the original checker. -/
structure MethodRegular (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (ptr address : Word) (method : UInt8)
    (size : hash.length = 20) (w : LegacyScratch)
    (origin target u t d ctor back call s message r y : State) : Prop where
  /-- This caller submitted the complete preimage through the selected writer. -/
  written : MethodMessage flags tx i coin hash signature key ptr address method size w
    origin target u t d ctor back call s message
  /-- The two Finalize calls, reset and intermediate Write end at the guard. -/
  hashed : ModeDigestWritten method tx i coin hash signature message r w.passes
  /-- The actual epilogue restores the original checker and returns the selected digest. -/
  resume : MethodDigest flags tx i coin hash signature key ptr address method
    origin target u t d r y
  /-- The epilogue does not overwrite the result of the final service. -/
  same : y.mem = r.mem

/-- The complete message and every choice of service scratch memories
give the exact digest and a checked return to the same checker. -/
theorem MethodMessage.finish
    (h : MethodMessage flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message)
    (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ r y, MethodRegular flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message r y := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have decision := h.version.decision
  have iv := (decision.memory size bound).source.writerIV size
  have frame := h.frame
  have mapped := Scan.Framed.mapped frame (separate (by decide) (by decide) (by decide)) iv
  obtain ⟨_, _, _, _, _, _, _, _, _, tail⟩ := h.path
  obtain ⟨r, digest⟩ := tail.doubleHash regular mapped w.passes
  have changes := digest.frame.changes frame
  obtain ⟨y, ret, mem, _, ptr, _⟩ := decision.leave digest changes
  refine ⟨r, y, h, digest, decision.finish ret ?_ size bound good ?_, mem⟩
  · rw [mem]
    exact changes
  rw [mem, ptr]
  exact digest.digest

/-- The transaction at the hash return is still the selected body,
index and coin amount supplied to the original checker. -/
theorem MethodRegular.fields
    (h : MethodRegular flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message r y) :
    Core.CheckerFields y.mem Core.Legacy.checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body := by
  rw [h.same]
  exact h.hashed.source.fields

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
