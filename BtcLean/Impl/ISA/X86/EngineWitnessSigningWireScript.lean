import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireCounted

/-!
  # The x86-64 signing input script header

  Checked claims:
  * The selected position supplies the program pointer and capacity 25.
  * Every other effective position supplies the saved nil slice.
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

/-- The selected original index is the only input that supplies a script. -/
def inputProgram (i n : Nat) (method : UInt8) (ptr : Word) : Word :=
  if TxCopy.position i n method.toUInt32 = i then ptr else 0

/-- The shortened script still has capacity 25. Absent scripts have no storage. -/
def inputCapacity (i n : Nat) (method : UInt8) : Word :=
  if TxCopy.position i n method.toUInt32 = i then 25 else 0

/-- A variable writer enters with the parent stream, script and
current caller preserved through the measured stack push. -/
structure VariableCall (p : Permissions) (link src cap : Word) (n : Nat)
    (prior : List UInt8) (s t : State) : Prop where
  /-- The call comes from a checked writer path. -/
  trace : CheckedTrace p s t
  /-- The entered writer receives this exact source and length. -/
  entry : VariableEntry link src cap n t
  /-- The parent saves and the transaction are unchanged. -/
  frame : WireFrame s.mem t.mem (wireInputSP + 72).toNat
  /-- The thread-local base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The prior stream survives the link write. -/
  ready : WireWriter t.mem prior

/-- The actual slice includes the measured length of the effective
input's script and the pointer and capacity from the signing edit. -/
theorem InputPort.scriptCall (port : InputPort tx i hash sig method ptr q n prior 69 s) :
    ∃ t, VariableCall port.held.ctx.space.outputs.grant (btcdAMD64WriteTxInBufBase + 135)
      (inputProgram i n method ptr) (inputCapacity i n method)
      port.held.item.scriptSig.code.val.length prior s t := by
  have ready := SigningSerial.inputMethod port.ready.linked
  have prev := CloneOutput.prior port.held.ctx.space
  have active := port.held.ctx.indexed port.held.active
  obtain ⟨top, bp, gor, _, low, high⟩ := port.caller
  obtain ⟨_, _, tab, obj, protocol, row, buf, len, room⟩ := port.input
  obtain ⟨_, t, path, pc, stack, base, g, fs, lo, hi, src, count, cap, ax, bx, cx, addr,
      size, space, mem⟩ :=
    wireScriptCall (p := port.held.ctx.space.outputs.grant) (r := s.regs)
      (f := s.flags) (fs := s.fsBase) ready.1 ready.2.1 (cloneRead prev (by decide))
      port.held.row.1 (wireWritable prev (by decide) (by decide)) top port.result.1 row
  rw [← port.pc] at path
  have push : Framed s.mem t.mem (wireInputSP - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  rw [protocol] at cx
  refine ⟨t, path, ⟨pc, ⟨?_, by decide⟩,
    ⟨stack, base.trans bp, g.trans gor, lo.trans low, hi.trans high⟩,
    ⟨ax.trans tab, bx.trans obj, cx⟩, ⟨src.trans active.header.1, count.trans active.fields.2.2.1,
      cap.trans active.header.2.2⟩, addr.trans buf, size.trans len, space.trans room⟩,
    (WireFrame.stack push (by decide) (by decide)).restrict (by decide), fs,
    port.ready.stack push (by decide) (by decide)⟩
  rw [stack, mem, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
