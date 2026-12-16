import BtcLean.Impl.ISA.X86.VerifyUnlockOutputSource

/-!
  # The output cursor after complete fields

  The output vector is unchanged in ordinary SIGHASH_ALL signing.
  Its logical prefix starts with the already serialized inputs and
  the full CompactSize count.

  Checked claims:
  * Each prefix is the measured initial segment of the signing preimage.
  * The SHA count records that prefix's exact byte length.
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

variable {size : hash.length = 20}

/-- The signing stream through the first j outputs. -/
def outputBytes (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (j : Nat) : List UInt8 :=
  Spend.SerializerOutputs.bytes
    (Spend.LegacySigning.modified body i (Spend.LegacyInputs.keyHashScript hash signature size) 1) j

/-- Registers shared by the count return and the ends of complete outputs. -/
def OutputRegs (s : State) (n : Nat) : Prop :=
  s.regs 4 = hashSP ∧ s.regs 15 = transaction ∧ s.regs 13 = writerContext ∧
    s.regs 12 = word n ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false

/-- At each record boundary the checked caller holds the original output
count, its transaction and the entire prefix including earlier records. -/
structure OutputCursor (body : TxBody) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (size : hash.length = 20) (j : Nat) (s : State) : Prop where
  /-- The original source is intact. -/
  source : OutputSource body i coin s.mem
  /-- The full count is present even at the zero-output decision. -/
  regs : OutputRegs s body.outputs.val.length
  /-- The receiver has the exact signing stream through this output. -/
  stream : Core.Sha.Buffered s.mem writerContext (outputBytes body i hash signature size j)

/-- The actual SHA receiver holds the leading bytes of the independent
preimage and records their exact count at every valid cursor. -/
theorem OutputCursor.prefix (h : OutputCursor body i coin hash signature size j s)
    (fit : j ≤ body.outputs.val.length) :
    let len := (outputBytes body i hash signature size j).length
    readLE s.mem (writerContext + 96) 8 = word len ∧
    Core.Sha.Buffered s.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take len) := by
  refine ⟨h.stream.count, ?_⟩
  rw [outputBytes, Core.Legacy.outputs_take h.source.valid size fit]
  exact h.stream

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
