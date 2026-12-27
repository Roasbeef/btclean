import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountFill

/-!
  # The actual RV64 output amount submission

  Checked claims:
  * The call receives the eight bytes written for the effective output.
  * The checked path starts at the same earlier row entry.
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

/-- The interface call reached through both sets of saves and the
eight measured stores, before any SHA effect. -/
structure AmountCall (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (t : State) : Prop where
  /-- The same edited row, caller and earlier bytes remain live. -/
  held : OutputHeld baseMem tx i h sig method ptr n t.mem
  /-- The stream includes all and only the earlier records. -/
  ready : WireWriter t.mem (SerializerOutputs.bytes held.ctx.effective n)
  /-- The live output fields follow the same caller. -/
  slots : OutputSlots t.mem (TxCopy.outputRow n)
  /-- The linked dynamic target is the SHA method. -/
  pc : t.pc = btcdRV64ShaWriteBase ∧ t.regs 5 = btcdRV64ShaWriteBase
  /-- The call returns to the output writer's error test. -/
  ret : t.regs 1 = btcdRV64WriteTxOutBufBase + 168
  /-- The stack and goroutine remain live. -/
  caller : t.regs 2 = wireOutputSP ∧ t.regs 27 = 0x6000
  /-- The receiver sees the entire eight-byte scratch area. -/
  args : t.regs 10 = hashPtr ∧ t.regs 11 = buffer ∧ t.regs 12 = 8 ∧ t.regs 13 = 8
  /-- Reading the eight bytes gives the measured amount. -/
  value : readLE t.mem buffer 8 = held.item.value.toBitVec

/-- Each active output supplies exactly its own amount to the linked SHA method. -/
theorem OutputInvocation.send (inv : OutputInvocation baseMem tx i h sig method ptr n t) :
    ∃ u, CheckedTrace inv.held.ctx.space.outputs.grant t u ∧
      AmountCall baseMem tx i h sig method ptr n u := by
  obtain ⟨v, start, frame⟩ := inv.start
  obtain ⟨s, steps, filled⟩ := frame.fill
  have img := SigningSerial.outputMethod filled.live.ready.linked
  have access := CloneOutput.prior inv.held.ctx.space
  obtain ⟨u, call, loc, link, sp, g, method, rcvr, addr, width, cap, mem⟩ :=
<<<<<<< HEAD
    outputAmountCall (entry := btcdRV64ShaWriteBase) (p := inv.held.ctx.space.outputs.grant)
      (r := s.regs) img.1 img.2.1
=======
    outputAmountCall (p := inv.held.ctx.space.outputs.grant) (r := s.regs)
      (entry := btcdRV64ShaWriteBase) img.1 img.2.1
>>>>>>> refs/heads/th/gk1mvi
      (by rw [filled.writer.1]; exact ⟨by decide, (readable (by decide)).mono access.2.1⟩)
      (by rw [filled.writer.1]; exact filled.live.ready.table)
  rw [← filled.pc] at call
  refine ⟨u, ((start.mono access).trans steps).trans call, mem.symm ▸ filled.live.held,
    ?_, mem.symm ▸ filled.live.slots, ⟨loc, method⟩, link,
    ⟨sp.trans filled.caller.1, g.trans filled.caller.2⟩,
    ⟨rcvr.trans filled.writer.2, addr.trans filled.slice.1, width.trans filled.slice.2.1,
      cap.trans filled.slice.2.2⟩, ?_⟩
  · change WireWriter u.mem (SerializerOutputs.bytes inv.held.ctx.effective n)
    rw [mem]; exact filled.live.ready
  change readLE u.mem buffer 8 = filled.live.held.item.value.toBitVec
  rw [mem]; exact filled.value

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
