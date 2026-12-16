import BtcLean.Impl.ISA.X86.VerifyUnlockModeTrailerWrite

/-!
  # Both x86-64 signing trailer words

  The last two stores copy the measured lock time and original
  method byte, including the input-selection flag.

  Checked claims:
  * Both calls deliver the complete preimage at the Finalize setup.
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
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

variable {rows : Nat → Fin 4 → Memory}

/-- Both final submissions and their preserved caller reach the
complete message in the same SHA receiver. -/
structure ModeTrailerWritten (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8)
    (size : hash.length = 20) (s out : State) (first second : Memory) : Prop where
  /-- The first return supplies the next caller and its prefix. -/
  path : ∃ lock mid tag,
    TrailerWrite s lock mid 136 (readLE s.mem (transaction + 52) 4)
      (coreAMD64SignatureHashBase + 1013)
      (modeOutputBytes method body i hash signature size
        (Core.Legacy.outputCount body i method.toUInt32)) first ∧
    TrailerWrite mid tag out 128 (readLE mid.mem (hashSP + 44) 4)
      (coreAMD64SignatureHashBase + 1045)
      (modeOutputBytes method body i hash signature size
        (Core.Legacy.outputCount body i method.toUInt32) ++
        ShaReply.argument lock.mem (hashSP + 136) 4) second
  /-- The sender's existing frame bounds both writes. -/
  frame : InputFrame s.mem out.mem
  /-- The original caller and selected transaction are still live. -/
  source : ModeOutputSource method body i coin out.mem
  /-- The serializer restored the writer and output count. -/
  regs : ModeOutputRegs method out (Core.Legacy.outputCount body i method.toUInt32)
  /-- The caller resumed at the first Finalize setup. -/
  pc : out.pc = coreAMD64SignatureHashBase + 1045
  /-- The SHA chaining state, partial block and byte count match the full preimage. -/
  stream : Core.Sha.Buffered out.mem writerContext
    (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i method.toUInt32)

/-- The complete row walk yields both remaining arguments in order
and reaches the first Finalize setup with no signing bytes omitted. -/
theorem ModeOutputsWritten.trailer
    (h : ModeOutputsWritten method body i coin hash signature size rows y s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (lockScratch methodScratch : Memory) :
    ∃ out, ModeTrailerWritten method body i coin hash signature size s out
      lockScratch methodScratch := by
  have src := h.live.source
  obtain ⟨code, ex⟩ := src.text
  have tx := h.live.regs.2.1
  obtain ⟨_, lock, path, step⟩ :=
    lockTimeCall (f := s.flags) (fs := s.fsBase) code ex h.live.regs.1
      (by rw [tx]; exact readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
  rw [← h.pc] at path
  rw [tx] at step
  have head := src.fields.2.toHeaderAt
  have copied : readLE lock.mem (hashSP + 136) 4 = readLE s.mem (transaction + 52) 4 := by
    rw [(trailerRead step (.inl rfl)).1, head.lockTime]
    simp
  have bound : (modeOutputBytes method body i hash signature size
        (Core.Legacy.outputCount body i method.toUInt32)).length ≤
      2 ^ 24 := Spend.SerializerOutputs.bound src.limits size _
  obtain ⟨mid, a, frame, site, regs, data⟩ :=
    src.submit h.live.regs h.live.stream path step (.inl rfl) (by decide) (by omega) lockScratch
  have saved := src.serializer frame
  obtain ⟨_, tag, jump, call⟩ :=
    methodCall (f := mid.flags) (fs := mid.fsBase) saved.text.1 saved.text.2 regs.1
      (readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
  rw [← site] at jump
  have full : readLE tag.mem (hashSP + 128) 4 = method.toUInt32.toBitVec.zeroExtend 64 := by
    rw [(trailerRead call (.inr rfl)).1, saved.flags.2.2.1]
    simp [UInt8.toBitVec_toUInt32]
  obtain ⟨out, b, next, ret, keep, stream⟩ :=
    saved.submit regs data jump call (.inr rfl) (by decide)
      (by rw [List.length_append, ShaReply.argument, List.length_ofFn]
          change _ + 4 + 4 < _
          omega) methodScratch
  refine ⟨out, ⟨lock, mid, tag, a, b⟩, frame.trans next, saved.serializer next, keep, ret, ?_⟩
  rw [← head.finish_method src.valid regular size copied full]
  exact stream

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
