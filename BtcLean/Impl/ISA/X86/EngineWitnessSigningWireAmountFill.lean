import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountStart

/-!
  # The x86-64 amount in the scratch slice

  Checked claims:
  * The active output amount has been read through its actual grant.
  * Both scratch bounds and the writer registers survive the measured store.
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

/-- All eight scratch bytes now come from the effective amount. -/
structure AmountFilled (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (t : State) : Prop where
  /-- The measured caller fields survive the amount store. -/
  live : OutputLive tx i hash sig method ptr q n prior t.mem
  /-- The next instruction reads the writer method. -/
  pc : t.pc = btcdAMD64WriteTxOutBufBase + 91
  /-- The saved stack and segment are current. -/
  caller : t.regs 4 = wireOutputSP ∧ t.regs 14 = 0x6000 ∧ t.fsBase = q.fsBase ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- BP still selects the output caller immediately below the saved link. -/
  bp : t.regs 5 = wireOutputSP + 72
  /-- The dynamic writer pair is intact. -/
  writer : t.regs 0 = writerPtr ∧ t.regs 3 = hashPtr
  /-- The measured slice still has length and capacity eight. -/
  slice : t.regs 8 = buffer ∧ t.regs 9 = 8 ∧ t.regs 10 = 8
  /-- Reading the scratch bytes gives exactly the current output value. -/
  amount : readLE t.mem buffer 8 = live.held.item.value.toBitVec

/-- The original allocated row supplies all eight bytes for the scratch
write. The prior hash and both callers are unchanged. -/
theorem OutputInvocation.fill (inv : OutputInvocation tx i hash sig method ptr q n s) :
    ∃ t, CheckedTrace inv.held.ctx.space.outputs.grant s t ∧
      AmountFilled tx i hash sig method ptr q n
        (SerializerOutputs.bytes inv.held.ctx.effective n) t := by
  obtain ⟨u, steps, live, pc, tls, regs⟩ := inv.start
  have img := SigningSerial.outputMethod live.ready.linked
  have prev := CloneOutput.prior inv.held.ctx.space
  have addr : u.regs 8 = buffer := by rw [regs]; exact inv.slice.1
  have row : u.regs 6 = TxCopy.outputRow n := by rw [regs]; exact inv.record
  obtain ⟨_, t, step, loc, saved, fs, mem⟩ :=
    wireAmountFill (p := inv.held.ctx.space.outputs.grant) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) img.1 img.2.1
      (by rw [row]; simpa using live.held.row.field 0 8 (by decide))
      (by rw [addr]
          exact scratchSpace.2.2.2.1.mono (fun a h => ⟨h.1, prev.2.2 a h.2⟩))
  rw [← pc] at step
  rw [addr, row] at mem
  have frame : Framed u.mem t.mem buffer 8 := by
    rw [mem]; exact fun _ _ gap => gap.read_store _ _
  obtain ⟨_, _, gor, seg, lo, hi⟩ := inv.caller
  refine ⟨t, steps.trans step, live.buffered frame, loc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saved, regs]
    exact ⟨rfl, gor, fs.trans (tls.trans seg), lo, hi⟩
  · rw [saved, regs]; rfl
  · rw [saved, regs]; exact inv.writer
  · rw [saved, regs]; exact inv.slice
  change readLE t.mem buffer 8 = live.held.item.value.toBitVec
  rw [mem, readLE_store64]
  exact (live.held.ctx.outputIndexed live.held.regular live.held.active).fields.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
