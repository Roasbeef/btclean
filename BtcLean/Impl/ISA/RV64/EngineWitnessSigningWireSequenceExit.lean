import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSequence

/-!
  # The real RV64 input return

  Checked claims:
  * The fifth reply appends exactly the measured sequence.
  * The input epilogue returns to the actual cursor with both error words nil.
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

/-- At the incoming input continuation, the serializer retains its
effective record and the stated byte prefix. -/
structure InputReturned (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (bytes : List UInt8) (v : State) : Prop where
  /-- The table and cursor remain available to advance the loop. -/
  held : InputHeld baseMem tx i h sig method ptr n v.mem
  /-- All transmitted fields are in the digest. -/
  ready : WireWriter v.mem bytes
  /-- The actual return address identifies the body error test. -/
  pc : v.pc = btcdRV64TxEncodeBodyBase + 350
  /-- The restored frame and thread belong to the caller. -/
  caller : v.regs 2 = bodySP ∧ v.regs 27 = 0x6000
  /-- The result is a nil error interface. -/
  result : v.regs 10 = 0 ∧ v.regs 11 = 0

/-- The sequence writer's live response supplies both forwarded
return words and the bytes at the checked input continuation. -/
theorem SequenceCall.exit (res : SequenceCall baseMem tx i h sig method ptr n prior u)
    (grant : ShaWriteGrant scratch (btcdRV64WriteTxInBufBase + 180)
      prior (Codec.encode res.held.item.sequence) u t) :
    ∃ z, CheckedTrace permissions t z ∧
      InputReturned baseMem tx i h sig method ptr n
        (prior ++ Codec.encode res.held.item.sequence) z := by
  have obj := res.call.args.1
  have stack := res.call.caller.1
  have link := grant.savedLink stack obj (by decide) (by decide)
  have held := res.held.written grant stack obj (by decide) (by decide)
  have ready := res.ready.afterWrite grant stack obj (by decide) (by decide)
  have img := SigningSerial.inputMethod ready.linked
  have sp := grant.caller.1.trans stack
  obtain ⟨z, run, pc, top, gor, status, value, mem⟩ :=
    wireSequenceReturn (r := t.regs) (btcdRV64TxEncodeBodyBase + 350) img.1 img.2.1
      (by rw [sp]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [sp, link]; simpa using res.input.1) (by decide)
  rw [← grant.pc] at run
  rw [sp] at top
  exact ⟨z, run, mem.symm ▸ held, mem.symm ▸ ready, pc,
    ⟨top, gor.trans (grant.caller.2.trans res.call.caller.2)⟩,
    ⟨status.trans grant.result.2.1, value.trans grant.result.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
