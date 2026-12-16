import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputSource

/-!
  # The measured payload of an RV64 output

  Checked claims:
  * The actual writer arguments recover the complete edited script.
  * The access span uses only the retained script pool or an empty slice.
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

/-- The writer arguments read precisely the current script. -/
theorem OutputPayloadCall.bytes (call : OutputPayloadCall baseMem tx i h sig method ptr n prior u) :
    ShaReply.argument u.mem (u.regs 11) (u.regs 12) =
      call.live.held.item.scriptPubKey.code.val := by
  have row := call.live.held.ctx.outputIndexed call.live.held.active
  rw [call.args.2.1, call.args.2.2.1, outputSource, ← row.pointer,
    OutputHeld.item, ← row.fields.2.1]
  exact row.fields.2.2

/-- Both lengths come from one measured field. The pointer is either
inside the original pool or nil with zero length. -/
theorem OutputPayloadCall.slice (call : OutputPayloadCall baseMem tx i h sig method ptr n prior u) :
    u.regs 12 = u.regs 13 ∧
      ((0x3200000 ≤ (u.regs 11).toNat ∧ (u.regs 11).toNat + (u.regs 12).toNat ≤ 0x3300000) ∨
      (u.regs 11 = 0 ∧ u.regs 12 = 0)) := by
  rw [call.args.2.1, call.args.2.2.1, call.args.2.2.2, call.live.held.scriptLength, outputSource]
  refine ⟨rfl, ?_⟩
  split
  · exact .inr ⟨rfl, rfl⟩
  have valid := (call.live.held.ctx.outputIndexed call.live.held.active).valid
  have range := outputScriptExtent call.live.held.ctx.space.bounds n valid
  left
  rw [word, BitVec.toNat_ofNat]
  exact ⟨range.1, (Nat.add_le_add_left (Nat.mod_le _ _) _).trans range.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
