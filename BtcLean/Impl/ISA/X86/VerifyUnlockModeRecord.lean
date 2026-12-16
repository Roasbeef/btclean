import BtcLean.Impl.ISA.X86.VerifyUnlockModeScript
import BtcLean.Impl.ISA.X86.VerifyUnlockModeChoice
import BtcLean.Impl.ISA.X86.VerifyUnlockModeNext
import BtcLean.Impl.ISA.X86.VerifyUnlockScanFrames

/-!
  # One x86-64 script-bearing record in the signing stream

  Five independent scratch choices accompany the two outpoint fields,
  length, script and original sequence. The final branch reads the
  effective input count.

  Checked claims:
  * The recorded transition preserves the outer caller and reaches its successor.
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

/-- The caller exits when the effective input vector has been consumed. -/
def modeSite (body : TxBody) (method : UInt8) (j : Nat) : Word :=
  if j < inputCount body method.toUInt32 then coreAMD64SignatureHashBase + 324
  else coreAMD64SignatureHashBase + 960

/-- The selected record uses the same input for both outpoint writes
and the sequence. Both script scans read the same supplied program. -/
def ModeChosen (method : UInt8) (body : TxBody) (i j : Nat) (bytes code : List UInt8)
    (x : TxIn) (work : Fin 5 → Memory) (s out : State) : Prop :=
  let point := pointChunk bytes x
  ∃ mid last arm wrote back, ModePointWrites method i s mid last j bytes x (work 0) (work 1) ∧
    CheckedTrace permissions last arm ∧ arm.pc = coreAMD64SignatureHashBase + 397 ∧
    InputFrame last.mem arm.mem ∧
    ModeScriptWrites arm wrote i j point code (work 2) (work 3) ∧
    InputWrite wrote back (j + 1) (coreAMD64SignatureHashBase + 947) (scriptChunk point code)
      (Codec.encode x.sequence) (work 4) ∧
    CheckedTrace permissions back out ∧ out.pc = modeSite body method (j + 1) ∧ out.mem = back.mem

/-- The scanner, including initialization, writes only to loop temporaries. -/
theorem ModePass.frame (h : ModePass counting i j n s out) : InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, mem, pass⟩ := h.path
  have setup := (scanLocal_frame s.mem counting).1
  rw [← mem] at setup
  exact setup.trans pass.frame.loopFrame

/-- Both script traversals and their writes preserve the caller's saved fields. -/
theorem ModeScriptWrites.frame (h : ModeScriptWrites s out i j bytes data first second) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, _, count, size, payload, write, _⟩ := h
  exact count.frame.trans (size.frame.trans (payload.frame.trans write.frame))

/-- All five writes fit in the same protected input frame. -/
theorem ModeChosen.frame (h : ModeChosen method body i j bytes data x work s out) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, _, _, point, _, _, frame, written, seq, _, _, mem⟩ := h
  rw [mem]
  exact point.frame.trans (frame.trans (written.frame.trans seq.frame))

/-- The checked exit selects the next cursor's site. -/
theorem ModeChosen.site (h : ModeChosen method body i j bytes data x work s out) :
    out.pc = modeSite body method (j + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, site, _⟩ := h
  exact site

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
