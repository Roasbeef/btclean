import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputData
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireCountKept
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputCount

/-!
  # The RV64 body caller at the output count

  Checked claims:
  * The measured transaction length selects the correct compact width.
  * The new link belongs to the caller that sent all inputs.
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

/-- The exhausted input cursor calls the CompactSize writer with the
actual output count. NONE follows the same path with a zero length. -/
theorem InputsComplete.countCall (done : InputsComplete baseMem tx i h sig method ptr u) :
    ∃ s, CheckedTrace permissions u s ∧ s.mem = u.mem ∧
      WireCountEntry inputCountSP (btcdRV64TxEncodeBodyBase + 384)
        done.ctx.effective.outputs.val.length s := by
  have img := SigningSerial.bodyMethod done.ready.linked
  obtain ⟨_, _, tag, obj, p, _, buf, width, space⟩ := done.ctx.saved
  obtain ⟨v, jump, target, link, sp, thread, t1, t2, proto, count, addr, n, capacity, same⟩ :=
    serializerOutputCount img.1 img.2.1 (readable (by decide)) (by decide) done.caller.1
      (by rw [done.source]; exact ⟨by decide, readable (by decide)⟩)
  rw [← done.pc] at jump
  rw [serializerWord u.mem (bodySP + 144), p] at proto
  rw [done.source] at count
  obtain ⟨size, fits⟩ := done.ctx.outputLength
  refine ⟨v, jump, same, target, ⟨link, by decide⟩, ⟨sp, thread.trans done.caller.2⟩,
    ⟨t1.trans tag, t2.trans obj⟩, ⟨proto, ?_, lt_of_le_of_lt fits (by decide)⟩,
    ⟨addr.trans buf, n.trans width, capacity.trans space⟩, by decide⟩
  rw [size]
  exact count.trans done.ctx.data.fields.outputs.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
