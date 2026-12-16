import BtcLean.Impl.ISA.X86.ExecuteWireOutputReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountWritten

/-!
  # The x86-64 output script header

  Checked claims:
  * After an eight-byte write the same output supplies the script pointer and both lengths.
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

/-- The active output script address reflects the SINGLE blanking pass. -/
def outputProgram (body : TxBody) (i n : Nat) (method : UInt8) : Word :=
  if n < TxCopy.blankCount i method.toUInt32 then 0 else TxFixture.outputScript body n

/-- The output prefix now includes the full amount. -/
def OutputHeld.amountBytes (held : OutputHeld tx i hash sig method ptr q n m) : List UInt8 :=
  SerializerOutputs.bytes held.ctx.effective n ++ Codec.encode held.item.value

/-- The actual slice includes the measured length of the effective
output script and the pointer and capacity from the signing edit. -/
theorem AmountWritten.scriptCall (port : AmountWritten tx i hash sig method ptr q n s) :
    ∃ t, VariableCall port.held.ctx.space.outputs.grant (btcdAMD64WriteTxOutBufBase + 183)
      (outputProgram tx.body i n method) (word port.held.item.scriptPubKey.code.val.length)
      port.held.item.scriptPubKey.code.val.length port.held.amountBytes s t := by
  have ready := SigningSerial.outputMethod port.live.ready.linked
  have prev := CloneOutput.prior port.held.ctx.space
  have active := port.held.ctx.outputIndexed port.held.regular port.held.active
  obtain ⟨top, gor, _, low, high⟩ := port.caller
  obtain ⟨_, _, tab, obj, protocol, row, buf, len, room⟩ := port.live.slots
  obtain ⟨_, t, path, pc, stack, base, g, fs, lo, hi, src, count, cap, ax, bx, cx, addr,
      size, space, mem⟩ :=
    wireOutputScript (p := port.held.ctx.space.outputs.grant) (r := s.regs)
      (f := s.flags) (fs := s.fsBase) ready.1 ready.2.1 (cloneRead prev (by decide))
      port.held.row (wireWritable prev (by decide) (by decide)) top port.result.2.1 row
  rw [← port.pc] at path
  have push : Framed s.mem t.mem (wireOutputSP - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  rw [protocol] at cx
  refine ⟨t, path, ⟨pc, ⟨?_, by decide⟩,
    ⟨stack, base.trans port.bp, g.trans gor, lo.trans low, hi.trans high⟩,
    ⟨ax.trans tab, bx.trans obj, cx⟩, ⟨src.trans active.pointer, count.trans active.fields.2.1,
      cap.trans (active.capacity.trans active.fields.2.1)⟩,
    addr.trans buf, size.trans len, space.trans room⟩,
    (WireFrame.stack push (by decide) (by decide)).restrict (by decide), fs,
    port.live.ready.stack push (by decide) (by decide)⟩
  rw [stack, mem, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
