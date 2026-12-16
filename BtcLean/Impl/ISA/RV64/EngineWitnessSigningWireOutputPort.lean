import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputPermit

/-!
  # Return from the RV64 counted script writer

  Checked claims:
  * The real saved output link names the +216 epilogue.
  * The output slots and earlier loop cursor survive every SHA scratch.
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

/-- The output writer has its own frame again, with the script
payload appended and a nil result from the counted-byte helper. -/
structure OutputPort (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (z : State) : Prop where
  /-- The original output array and caller remain live. -/
  held : OutputHeld baseMem tx i h sig method ptr n z.mem
  /-- The stream now includes the script payload. -/
  ready : WireWriter z.mem prior
  /-- All saved interface words and links remain live. -/
  output : OutputSlots z.mem (TxCopy.outputRow n)
  /-- The actual return reaches the output epilogue. -/
  pc : z.pc = btcdRV64WriteTxOutBufBase + 216
  /-- The 64-byte inner frame has been unwound. -/
  caller : z.regs 2 = wireOutputSP ∧ z.regs 27 = 0x6000
  /-- Both words of the script writer's error pair are nil. -/
  result : z.regs 10 = 0 ∧ z.regs 11 = 0

/-- The actual SHA reply appends this payload and leaves both links
live. The counted-byte return then reaches the output writer's epilogue. -/
theorem OutputPayloadCall.exit (call : OutputPayloadCall baseMem tx i h sig method ptr n prior u)
    (grant : ShaWriteGrant scratch (btcdRV64WriteVarBytesBufBase + 116)
      prior call.live.held.item.scriptPubKey.code.val u t) :
    ∃ z, CheckedTrace permissions t z ∧
      OutputPort baseMem tx i h sig method ptr n
        (prior ++ call.live.held.item.scriptPubKey.code.val) z := by
  have obj := call.args.1
  have stack := call.caller.1
  have above : WireAbove u.mem t.mem (wireVariableSP.toNat + 40) :=
    grant.above stack obj (by decide) (by decide)
  have link := grant.savedLink stack obj (by decide) (by decide)
  have held := call.live.held.written grant stack obj (by decide) (by decide)
  have ready := call.live.ready.afterWrite grant stack obj (by decide) (by decide)
  have output : OutputSlots t.mem (TxCopy.outputRow n) := by
    unfold OutputSlots
    simp (disch := decide) only [above.read]
    exact call.live.output
  have img := SigningSerial.variableMethod ready.linked
  have sp := grant.caller.1.trans stack
  obtain ⟨z, run, pc, top, gor, status, value, mem⟩ :=
    variableReturn (r := t.regs) (btcdRV64WriteTxOutBufBase + 216) img.1 img.2.1
      (by rw [sp]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [sp, link]; simpa using call.live.slots.1) (by decide)
  rw [← grant.pc] at run
  rw [sp] at top
  exact ⟨z, run, mem.symm ▸ held, mem.symm ▸ ready, mem.symm ▸ output,
    pc, ⟨top, gor.trans (grant.caller.2.trans call.caller.2)⟩,
    ⟨status.trans grant.result.2.1, value.trans grant.result.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
