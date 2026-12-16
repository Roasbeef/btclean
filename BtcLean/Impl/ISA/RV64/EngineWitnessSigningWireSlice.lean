import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePayload

/-!
  # The effective signing script in RV64 registers

  Checked claims:
  * The actual record supplies the payload and available capacity.
  * An omitted input has a zero length, a nil pointer and no byte reads.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The measured script length is small enough to be a machine word. -/
theorem InputHeld.scriptLength (held : InputHeld baseMem tx i h sig method ptr n m) :
    (word held.item.scriptSig.code.val.length).toNat = held.item.scriptSig.code.val.length := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt held.scriptBound (by decide))]

/-- The exact bytes in the SHA argument agree with the independently
edited script of the current effective input. -/
theorem PayloadCall.bytes (call : PayloadCall baseMem tx i h sig method ptr n prior u) :
    ShaReply.argument u.mem (u.regs 11) (u.regs 12) = call.live.held.item.scriptSig.code.val := by
  have index := call.live.held.ctx.indexed call.live.held.active
  rw [call.args.2.1, call.args.2.2.1, wireScriptAddress, ← index.header.1,
    InputHeld.item, ← index.fields.2.2.1]
  exact index.fields.2.2.2.1

/-- The saved script has capacity 25 at the selected input.
Every other input has a nil pointer and length and capacity zero. -/
theorem PayloadCall.slice (call : PayloadCall baseMem tx i h sig method ptr n prior u) :
    (u.regs 11 = ptr ∧ (u.regs 12).toNat ≤ 25 ∧ u.regs 13 = 25) ∨
      (u.regs 11 = 0 ∧ u.regs 12 = 0 ∧ u.regs 13 = 0) := by
  have index := call.live.held.ctx.indexed call.live.held.active
  rw [call.args.2.1, call.args.2.2.1, call.args.2.2.2, wireScriptAddress, wireScriptCapacity]
  split
  · exact .inl ⟨rfl, call.live.held.scriptLength.trans_le call.live.held.scriptBound, rfl⟩
  rename_i other
  exact .inr ⟨rfl, index.fields.2.2.1.symm.trans (index.header.2.1.trans
    (ite_eq_right other)), rfl⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
