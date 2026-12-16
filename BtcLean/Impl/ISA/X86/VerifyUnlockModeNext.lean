import BtcLean.Impl.ISA.X86.VerifyUnlockModeSequence
import BtcLean.Impl.ISA.X86.VerifyUnlockInputNext

/-!
  # Testing the effective input count

  The actual length at +28 determines whether another record is addressed.

  Checked claims:
  * The checked branch after a sequence submission reaches +324 or +960.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open Core.Legacy (inputCount)

/-- The sequence return selects the next record or exits the input loop,
carrying the same accumulated signing bytes to that destination. -/
theorem ModeCursor.advance
    (h : ModeCursor method body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 947)
    (step : j ≤ inputCount body method.toUInt32) :
    ∃ y, CheckedTrace permissions s y ∧
      y.pc = (if j < inputCount body method.toUInt32 then coreAMD64SignatureHashBase + 324
        else coreAMD64SignatureHashBase + 960) ∧
      y.mem = s.mem ∧ ModeCursor method body i coin hash signature j bytes y := by
  have bound : inputCount body method.toUInt32 ≤ 2 ^ 15 := by
    unfold inputCount
    split
    · decide
    exact h.source.limits.inputs
  obtain ⟨sp, arg, index, script, ctx, fs, df⟩ := h.regs
  obtain ⟨_, y, path, pc, tls, mem, rsp, txPtr, r14, bx, r13⟩ :=
    nextInput (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp index
      h.count step bound (readable (by decide))
  rw [← site] at path
  have trace : CheckedTrace permissions s y := path
  exact ⟨y, trace, pc, mem, h.same mem ⟨rsp, txPtr.trans arg, r14, bx.trans script,
    r13.trans ctx, tls.trans fs, trace.direction.trans df⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
