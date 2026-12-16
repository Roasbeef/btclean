import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsAccess

/-!
  # The x86-64 input helper invocation

  Checked claims:
  * The current input, scratch and writer are actual linked call arguments.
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

/-- A reached input writer with both caller slots and all measured
arguments tied to the same effective input. -/
structure InputInvocation (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (t : State) : Prop where
  /-- The caller retains its actual active index. -/
  held : InputHeld tx i hash sig method ptr q n t.mem
  /-- The hash contains the complete prefix before this input. -/
  ready : WireWriter t.mem (SerializerInputs.bytes held.ctx.effective n)
  /-- The checked PC identifies the loaded input helper. -/
  pc : t.pc = btcdAMD64WriteTxInBufBase
  /-- The actual return word points to the input error check. -/
  link : readLE t.mem (t.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 472
  /-- The body caller retains its stack, thread, segment and zero vector. -/
  caller : t.regs 4 = versionSP ∧ t.regs 5 = bodySP + 112 ∧ t.regs 14 = 0x6000 ∧
    t.fsBase = q.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The same writer and receiver are passed to this helper. -/
  writer : t.regs 0 = writerPtr ∧ t.regs 3 = hashPtr
  /-- Protocol and transaction versions are both 32-bit loads. -/
  versions : t.regs 1 = 0 ∧ t.regs 7 = tx.body.version.toBitVec.zeroExtend 64
  /-- The active row is selected through the current header. -/
  record : t.regs 6 = TxCopy.row (TxCopy.position i n method.toUInt32)
  /-- The scratch buffer uses all eight allocated bytes. -/
  slice : t.regs 8 = buffer ∧ t.regs 9 = 8 ∧ t.regs 10 = 8

/-- The checked table load, argument reloads and call use the accumulated
grants. The new link preserves all live inputs and prior hash data. -/
theorem InputSite.invoke (site : InputSite tx i hash sig method ptr q n s) :
    ∃ t, CheckedTrace site.held.ctx.space.outputs.grant s t ∧
      InputInvocation tx i hash sig method ptr q n t := by
  have img := SigningSerial.bodyEncoder site.ready.linked
  have prior := CloneOutput.prior site.held.ctx.space
  obtain ⟨_, _, _, tab, obj, proto, _, data, len, cap⟩ := site.held.ctx.saved
  obtain ⟨top, base, gor, seg, low, high⟩ := site.caller
  obtain ⟨_, t, trace, pc, sp, bp, g, fs, lo, hi, row, ver, ax, bx, cx, r8, r9, r10, mem⟩ :=
    serializerInputsCall (p := site.held.ctx.space.outputs.grant) (sp := bodySP)
      (f := s.flags) (fs := s.fsBase) img.1 img.2.1 (cloneRead prior (by decide)) site.slot.1
      (by rw [site.slice.1]; exact cloneRead prior (by decide))
      ((writable (by decide) (by decide)).mono (fun a h => ⟨h.1, prior.2.2 a h.2⟩)) top
  rw [← site.pc] at trace
  have frame : Framed s.mem t.mem versionSP 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have held := site.held.after (WireFrame.stack frame (by decide) (by decide)) (by decide)
  rw [site.version] at ver
  rw [proto] at cx
  refine ⟨t, trace, held, site.ready.stack frame (by decide) (by decide), pc, ?_,
    ⟨sp, bp.trans base, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩,
    ⟨ax.trans tab, bx.trans obj⟩, ⟨cx, ver⟩, row.trans site.slot.2,
    r8.trans data, r9.trans len, r10.trans cap⟩
  rw [mem, sp, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
