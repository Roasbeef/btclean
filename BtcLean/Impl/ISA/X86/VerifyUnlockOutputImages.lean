import BtcLean.Impl.ISA.X86.VerifyUnlockInputsWitness
import BtcLean.Impl.ISA.X86.EvalLegacyOutputCount
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.Core.LegacyOutputBytes
import BtcLean.Impl.ISA.Core.LegacyOutputStream

/-!
  # Linked code used after input serialization

  The same loaded memory supplies the output writer, the final SHA
  operation and the reset for the second digest. A writable frame
  cannot alter any of their executable bytes.

  Checked claims:
  * All three images are present in the selected caller.
  * Every local write preserves their executable mappings.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

/-- Each remaining helper has its pinned bytes and execute permission. -/
def OutputImages (m : Memory) : Prop :=
  (Mapped coreAMD64OutputWriterBase coreAMD64OutputWriter m ∧
    UserSpan permissions.executable coreAMD64OutputWriterBase coreAMD64OutputWriter.size) ∧
  (Mapped coreAMD64Sha256FinalizeBase coreAMD64Sha256Finalize m ∧
    UserSpan permissions.executable coreAMD64Sha256FinalizeBase coreAMD64Sha256Finalize.size) ∧
  (Mapped coreAMD64Sha256ResetBase coreAMD64Sha256Reset m ∧
    UserSpan permissions.executable coreAMD64Sha256ResetBase coreAMD64Sha256Reset.size)

/-- The loaded executable images supply all three helper bodies. -/
theorem Source.outputImages [supplied : Core.CallerMemory (BitVec 64)]
    (h : Source hash m) (size : hash.length = 20) : OutputImages m := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have ex0 : UserSpan permissions.executable coreAMD64OutputWriterBase
      coreAMD64OutputWriter.size := executable (by decide) (by decide +kernel)
  have ex1 : UserSpan permissions.executable coreAMD64Sha256FinalizeBase
      coreAMD64Sha256Finalize.size := executable (by decide) (by decide +kernel)
  have ex2 : UserSpan permissions.executable coreAMD64Sha256ResetBase
      coreAMD64Sha256Reset.size := executable (by decide) (by decide +kernel)
  exact ⟨⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64OutputWriterBase) ok rfl)
    ex0 (held (by decide +kernel)) (by decide), ex0⟩,
    ⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64Sha256FinalizeBase) ok rfl)
    ex1 (held (by decide +kernel)) (by decide), ex1⟩,
    ⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64Sha256ResetBase) ok rfl)
    ex2 (held (by decide +kernel)) (by decide), ex2⟩⟩

/-- All three bodies survive an arbitrary writable stack frame. -/
theorem OutputImages.after {lo : Word} {len : Nat} (h : OutputImages m)
    (frame : Scan.Framed m heap lo len) (wr : UserSpan permissions.writable lo len) :
    OutputImages heap := by
  obtain ⟨⟨row, a⟩, ⟨final, b⟩, reset, c⟩ := h
  exact ⟨⟨frame.mapped (Eval.Payload.textAway wr a) row, a⟩,
    ⟨frame.mapped (Eval.Payload.textAway wr b) final, b⟩,
    frame.mapped (Eval.Payload.textAway wr c) reset, c⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
