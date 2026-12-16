import BtcLean.Impl.ISA.X86.VerifyUnlockInputSequence
import BtcLean.Impl.ISA.X86.VerifyUnlockInputNext

/-!
  # Completing one signing input

  Every method-one record ends with the original sequence. Both
  script branches rejoin at the same load from the active input.

  Checked claims:
  * The writer appends the sequence, obtaining the independent
    prefix for the next cursor, then takes the actual loop test.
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

variable {body : TxBody} {mid : State}

variable {x : TxIn}

/-- The bytes through the output index of the active record. -/
def pointChunk (bytes : List UInt8) (x : TxIn) : List UInt8 :=
  bytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout

/-- Add the length and raw script bytes to the current record's outpoint. -/
def scriptChunk (bytes script : List UInt8) : List UInt8 :=
  bytes ++ CompactSize.encode (UInt64.ofNat script.length) ++ script

/-- The next input starts at the loop head. When the cursor equals the
count, the output stage follows instead. -/
def inputSite (body : TxBody) (j : Nat) : Word :=
  if j < body.inputs.val.length then coreAMD64SignatureHashBase + 324
    else coreAMD64SignatureHashBase + 960

/-- The measured sequence call and following unsigned test connect the
script arm to the next cursor without further writes. -/
def SequencePath (body : TxBody) (s out : State) (j : Nat) (bytes : List UInt8)
    (x : TxIn) (scratch : Memory) : Prop :=
  ∃ back, InputWrite s back (j + 1) (coreAMD64SignatureHashBase + 947) bytes
    (Codec.encode x.sequence) scratch ∧ CheckedTrace permissions back out ∧
    out.pc = inputSite body (j + 1) ∧ out.mem = back.mem

/-- The checked loop tail adds the original sequence and reaches the
next input or output stage with the correct serialized record prefix. -/
theorem InputCursor.finishInput (size : hash.length = 20)
    (active : j < body.inputs.val.length)
    (h : InputCursor body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 903)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (equal : bytes ++ Codec.encode body.inputs.val[j].sequence =
      inputBytes body i hash signature size (j + 1)) (scratch : Memory) :
    ∃ out, SequencePath body s out j bytes body.inputs.val[j] scratch ∧
      InputCursor body i coin hash signature (j + 1)
        (inputBytes body i hash signature size (j + 1)) out := by
  have fits : bytes.length + 4 < 2 ^ 64 := by
    have bound : (inputBytes body i hash signature size (j + 1)).length ≤ 2 ^ 22 :=
      Spend.SerializerInputs.bound h.source.limits size (j + 1)
    rw [← equal, List.length_append,
      show (Codec.encode body.inputs.val[j].sequence).length = 4 from rfl] at bound
    omega
  obtain ⟨back, run, live⟩ := h.writeSequence pc offset active fits scratch
  obtain ⟨out, path, site, mem, done⟩ := live.advance run.pc active
  rw [equal] at done
  exact ⟨out, ⟨back, run, path, site, mem⟩, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
