import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyState

/-!
  # The actual body writer inputs

  Checked claims:
  * The transaction argument and saved hash type at the
    encoder body reconstruct the independent signing preimage.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Script.Sighash BtcLean.Serialize

/-- The receiver and four-byte signing method select the independent
legacy message. The encoder has yet to emit these bytes. -/
def BodyMessage (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (q : State) : Prop :=
  let header := TxRead.body q.mem (q.regs 0)
  let tag := UInt32.ofBitVec ((readLE q.mem (q.regs 4 + 224) 4).truncate 32)
  let bytes := Codec.encode header ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode hash sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode hash sig) tx i method.toUInt32

/-- The measured body address and saved method agree with both
the independent preimage and its hash for this signing mode. -/
theorem SerializerAt.message {q r : State} (state : SerializerAt tx i hash sig method ptr x r q)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    BodyMessage tx i hash sig method q := by
  unfold BodyMessage
  dsimp only
  rw [state.call.tx, state.call.caller.1, show poolSP + 224 = encodeSP + 56 by decide]
  have fields := state.data.fields size regular
  have valid := state.data.original.valid
  exact ⟨congrArg UInt32.ofBitVec state.slots.tag,
    TxCopy.body_preimage size valid regular state.slots.tag fields,
    TxCopy.body_digest (tx := tx) size valid regular state.slots.tag fields⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
