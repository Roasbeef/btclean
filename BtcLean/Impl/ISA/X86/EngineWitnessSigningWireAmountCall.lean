import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountFill

/-!
  # The actual x86-64 SHA amount arguments

  Checked claims:
  * The dynamic method receives the full eight-byte amount and both measured bounds.
  * The caller link and retained fields survive the latest stack push.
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

/-- The actual SHA call and its eight-byte argument. -/
structure AmountCall (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (u : State) : Prop where
  /-- The body and output helper retain their live words. -/
  live : OutputLive tx i hash sig method ptr q n prior u.mem
  /-- The call enters the SHA method measured at the interface slot. -/
  pc : u.pc = btcdAMD64ShaWriteBase ∧ u.regs 2 = btcdAMD64ShaWriteBase
  /-- The stack holds the actual caller's continuation. -/
  link : readLE u.mem (u.regs 4) 8 = btcdAMD64WriteTxOutBufBase + 109
  /-- The stack, thread, segment and zero vector reach this call. -/
  caller : u.regs 4 = wireOutputSP - 8 ∧ u.regs 14 = 0x6000 ∧ u.fsBase = q.fsBase ∧
    u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- BP still selects the output caller immediately below the saved link. -/
  bp : u.regs 5 = wireOutputSP + 72
  /-- The receiver and slice length and capacity are the measured ones. -/
  args : u.regs 0 = hashPtr ∧ u.regs 3 = buffer ∧ u.regs 1 = 8 ∧ u.regs 7 = 8
  /-- The actual submitted amount agrees with this output. -/
  value : readLE u.mem buffer 8 = live.held.item.value.toBitVec

/-- The output writer enters SHA through the dynamic slot. The pushed
link neither changes the amount nor displaces any live caller field. -/
theorem OutputInvocation.send (inv : OutputInvocation tx i hash sig method ptr q n s) :
    ∃ u, CheckedTrace (hashAccess inv.held.ctx.space.outputs.grant) s u ∧
      AmountCall tx i hash sig method ptr q n
        (SerializerOutputs.bytes inv.held.ctx.effective n) u := by
  obtain ⟨t, steps, fill⟩ := inv.fill
  have img := SigningSerial.outputMethod fill.live.ready.linked
  have prev := CloneOutput.prior inv.held.ctx.space
  obtain ⟨top, gor, seg, low, high⟩ := fill.caller
  obtain ⟨tab, obj⟩ := fill.writer
  obtain ⟨src, len, cap⟩ := fill.slice
  obtain ⟨_, u, run, pc, target, sp, bp, g, fs, lo, hi, ax, bx, cx, di, mem⟩ :=
    wireAmountCall (p := inv.held.ctx.space.outputs.grant) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) img.1 img.2.1
      (by rw [tab]; exact cloneRead prev (by decide))
      (by rw [tab]; exact fill.live.ready.table)
      (by rw [top]; exact wireWritable prev (by decide) (by decide))
  rw [← fill.pc] at run
  rw [top] at sp mem
  have push : Framed t.mem u.mem (wireOutputSP - 8) 8 := by
    rw [mem]; exact fun _ _ gap => gap.read_store _ _
  have frame := WireFrame.stack push (by decide) (by decide)
  have after : OutputLive tx i hash sig method ptr q n
      (SerializerOutputs.bytes inv.held.ctx.effective n) u.mem :=
    ⟨fill.live.held.after frame (by decide), fill.live.ready.stack push (by decide) (by decide),
      fill.live.slots.keep frame (by decide)⟩
  refine ⟨u, hashAccess_trace (steps.trans run), after, ⟨pc, target⟩, ?_,
    ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩, bp.trans fill.bp,
    ⟨ax.trans obj, bx.trans src, cx.trans len, di.trans cap⟩, ?_⟩
  · rw [sp, mem, readLE_store64]
  exact (push _ _ (separate (by decide) (by decide) (by decide))).trans fill.amount

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
