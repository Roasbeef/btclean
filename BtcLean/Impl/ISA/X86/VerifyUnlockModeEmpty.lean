import BtcLean.Impl.ISA.X86.VerifyUnlockInputEmpty
import BtcLean.Impl.ISA.X86.VerifyUnlockModeCompact
import BtcLean.Impl.ISA.X86.VerifyUnlockModeChoice
import BtcLean.Impl.ISA.X86.EvalLegacyModeSkip

/-!
  # Empty script length on a nonselected row

  The branch uses the zero-valued local script before the sequence test.

  Checked claims:
  * The actual CompactSize caller contributes exactly one zero byte.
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

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}

/-- Writing zero returns to the inline-size test with the same input
offset and exactly one extra byte in the signing stream. -/
theorem ModeCursor.emptyLength
    (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 720)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (fits : bytes.length + 3 < 2 ^ 64) (scratch : Memory) :
    ∃ call out, InputLength s call out (coreAMD64SignatureHashBase + 750) 0 bytes scratch scratch ∧
      out.pc = coreAMD64SignatureHashBase + 750 ∧
      readLE out.mem (hashSP + 540) 4 = 0 ∧
      readLE out.mem (hashSP + 16) 8 = word (104 * j) ∧
      ModeCursor method body i coin hash signature j (bytes ++ [0]) out := by
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, len⟩ :=
    emptyScriptCall (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp
      (writable (by decide) (by decide)) (by decide) (by decide)
      (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have saved := emptyScriptFrame_slots s.mem coreAMD64SignatureHashBase
  have frame := emptyScriptFrame_live s.mem coreAMD64SignatureHashBase
  rw [← mem] at saved frame
  obtain ⟨out, step, link, compact, live⟩ :=
    h.compact (n := 0) path site fs top saved.1 (by decide) (obj.trans ctx) len
      ⟨txPtr.trans arg, r14.trans index, bx.trans script, r13.trans ctx⟩ frame.1 frame.2
      (by decide) fits scratch scratch
  refine ⟨call, out, step, link, ?_, ?_, live⟩
  · rw [compact _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), saved.2]
  rw [compact _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), mem, emptyScriptEffect _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), offset]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
