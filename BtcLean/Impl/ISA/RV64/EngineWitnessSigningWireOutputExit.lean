import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputPort

/-!
  # The RV64 output returns to the loop

  Checked claims:
  * The measured link selects the caller continuation at +464.
  * The same hash receiver and effective row survive the checked return.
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

/-- The return to the encoder leaves the nil pair, original cursor
and updated SHA receiver intact. -/
structure OutputReturned (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (v : State) : Prop where
  /-- The earlier row and caller words survive. -/
  held : OutputHeld baseMem tx i h sig method ptr n v.mem
  /-- The measured script has reached the same stream. -/
  ready : WireWriter v.mem prior
  /-- The actual saved link belongs to the serializer's output loop. -/
  pc : v.pc = btcdRV64TxEncodeBodyBase + 464
  /-- The encoder frame and thread are restored. -/
  caller : v.regs 2 = bodySP ∧ v.regs 27 = 0x6000
  /-- Both error words are nil. -/
  result : v.regs 10 = 0 ∧ v.regs 11 = 0

/-- The output epilogue restores its real link and both nil error words. -/
theorem OutputPort.finish (port : OutputPort baseMem tx i h sig method ptr n prior z) :
    ∃ v, CheckedTrace permissions z v ∧ OutputReturned baseMem tx i h sig method ptr n prior v := by
  have img := SigningSerial.outputMethod port.ready.linked
  obtain ⟨v, trace, pc, top, gor, ok, result, mem⟩ :=
    outputReturn (r := z.regs) (btcdRV64TxEncodeBodyBase + 464) img.1 img.2.1
      (by rw [port.caller.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [port.caller.1]; simpa using port.output.1) (by decide)
  rw [← port.pc] at trace
  rw [port.caller.1] at top
  exact ⟨v, trace, mem.symm ▸ port.held, mem.symm ▸ port.ready, pc,
    ⟨top, gor.trans port.caller.2⟩, ok.trans port.result.1, result.trans port.result.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
