import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAccess

/-!
  # The x86-64 active record and the SHA request

  Checked claims:
  * The real writer supplies the measured slice and the preceding stream.
  * The active input contributes exactly its original 32 transaction ID bytes.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- Each serializer call has a measured link, frame, readable slice
and incoming stream under the exact permissions after the four grants. -/
theorem WireWriter.request (ready : WireWriter u.mem prior)
    (space : TxCopy.Buffers permissions body)
    (pc : u.pc = btcdAMD64ShaWriteBase) (ret : readLE u.mem (u.regs 4) 8 = link)
    (top : u.regs 4 = sp) (gor : u.regs 14 = 0x6000)
    (lo : 0x7000 + 80 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ 0x9000)
    (obj : u.regs 0 = hashPtr)
    (read : UserSpan space.outputs.grant.readable (u.regs 3) (u.regs 1).toNat)
    (count : (u.regs 1).toNat ≤ (u.regs 7).toNat)
    (address : (u.regs 1).toNat = 0 ∨ 0x9000 ≤ (u.regs 3).toNat)
    (limit : (u.regs 3).toNat + (u.regs 1).toNat ≤ 2 ^ 47)
    (away : DisjointRead hashPtr 120 (u.regs 3) (u.regs 1).toNat)
    (actual : ShaReply.argument u.mem (u.regs 3) (u.regs 1) = payload)
    (fits : prior.length + payload.length < 2 ^ 64) :
    ShaWriteRequest (hashAccess space.outputs.grant) link prior payload u := by
  have prev := CloneOutput.prior space
  have before : permissions.Within (hashAccess space.outputs.grant) :=
    ⟨fun a h => .inl (prev.1 a h), prev.2⟩
  obtain ⟨lower, upper⟩ := wireSeparate lo hi address limit
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  refine ⟨pc, ready.shaMethod space, ret, ?_, gor, ?_, ?_, ?_, ?_, ?_, ?_, obj,
    ?_, ?_, read, count, away, ?_, ?_, ?_, actual, fits⟩
  · rw [top]; exact cloneRead before (by omega)
  · rw [gor]; exact ready.guard
  · rw [gor]; exact cloneRead before (by decide)
  · rw [top]; exact lo
  · rw [top]; exact hi
  · rw [top]
    exact wireWritable before (by decide) (by change 0x7000 + (sp.toNat - 0x7000) ≤ _; omega)
  · rw [top]; exact wireWritable before (by omega) (by omega)
  · rw [obj]; exact cloneRead before (by decide)
  · rw [obj]
    exact hashSpace.2.2.1.mono (fun a h => ⟨h.1, before.2.2 a h.2⟩)
  · rw [top]; exact lower
  · rw [top]; exact upper
  rw [obj]; exact ready.stream

/-- The current encoder input is selected by the measured loop index. -/
def InputHeld.item (held : InputHeld tx i hash sig method ptr q n m) : TxIn :=
  held.ctx.effective.inputs.val[n]'held.active

/-- One further encoded input fits the SHA byte counter. -/
theorem InputHeld.room (held : InputHeld tx i hash sig method ptr q n m) :
    (SerializerInputs.bytes held.ctx.effective n).length + 74 < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (SerializerInputs.bound (i := i)
    (sig := sig) (method := method.toUInt32) held.ctx.space.bounds held.ctx.size n) 74)
    (by decide)

/-- The actual SHA source is the transaction ID at the start of
the copied row selected for this signing input. -/
theorem WireHashCall.request (call : WireHashCall tx i hash sig method ptr q n u) :
    ShaWriteRequest (hashAccess call.held.ctx.space.outputs.grant)
      (btcdAMD64WriteOutPointBufBase + 66) (SerializerInputs.bytes call.held.ctx.effective n)
      call.held.item.prevout.txid.val u := by
  obtain ⟨obj, src, len, cap⟩ := call.args
  obtain ⟨read, high, limit⟩ := call.held.row
  refine call.state.ready.request call.held.ctx.space call.pc.1 call.link call.caller.1
    call.caller.2.2.1 (by decide) (by decide) obj ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [src, len]; simpa using read.field 0 32 (by decide)
  · rw [len, cap]
  · rw [src]; exact .inr ((by decide : 0x9000 ≤ 0x4070000).trans high)
  · rw [src, len]; exact (Nat.add_le_add_left (by decide) _).trans limit
  · rw [src, len]
    exact separate (by decide) (le_trans (Nat.add_le_add_left (by decide) _)
      (limit.trans (by decide : 2 ^ 47 ≤ 2 ^ 64))) (.inl (le_trans (by decide) high))
  · rw [src, len]; exact (call.held.ctx.indexed call.held.active).fields.1
  rw [call.held.item.prevout.txid.property]
  exact lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) call.held.room

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
