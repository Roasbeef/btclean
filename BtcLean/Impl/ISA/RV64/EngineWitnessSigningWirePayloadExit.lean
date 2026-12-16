import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePermit

/-!
  # The RV64 return from the payload write

  Checked claims:
  * All private SHA stacks preserve the +116 return link and input data.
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

/-- The actual SHA reply appends this payload and leaves both links
live. The counted-byte return then reaches the input writer's second
error test under the same edited input. -/
theorem PayloadCall.exit (call : PayloadCall baseMem tx i h sig method ptr n prior u)
    (grant : ShaWriteGrant scratch (btcdRV64WriteVarBytesBufBase + 116)
      prior call.live.held.item.scriptSig.code.val u t) :
    ∃ z, CheckedTrace permissions t z ∧
      InputPort baseMem tx i h sig method ptr n
        (prior ++ call.live.held.item.scriptSig.code.val) 116 z := by
  have obj := call.args.1
  have stack := call.caller.1
  have above : WireAbove u.mem t.mem (wireVariableSP.toNat + 40) :=
    grant.above stack obj (by decide) (by decide)
  have link := grant.savedLink stack obj (by decide) (by decide)
  have held := call.live.held.written grant stack obj (by decide) (by decide)
  have ready := call.live.ready.afterWrite grant stack obj (by decide) (by decide)
  have input : WireInputSlots t.mem (TxCopy.row (TxCopy.position i n method.toUInt32)) := by
    unfold WireInputSlots
    simp (disch := decide) only [above.read]
    exact call.live.input
  have img := SigningSerial.variableMethod ready.linked
  have sp := grant.caller.1.trans stack
  obtain ⟨z, run, pc, top, gor, status, value, mem⟩ :=
    variableReturn (r := t.regs) (btcdRV64WriteTxInBufBase + 116) img.1 img.2.1
      (by rw [sp]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [sp, link]; simpa using call.live.slots.1) (by decide)
  rw [← grant.pc] at run
  rw [sp] at top
  exact ⟨z, run, mem.symm ▸ held, mem.symm ▸ ready, mem.symm ▸ input,
    pc, ⟨top, gor.trans (grant.caller.2.trans call.caller.2)⟩,
    ⟨status.trans grant.result.2.1, value.trans grant.result.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
