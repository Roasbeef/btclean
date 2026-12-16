import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactBody

/-!
  # The complete RV64 effective input count transmission

  Checked claims:
  * The selected effective count admits the byte or FD encoding.
  * The checked return retains the caller and appends the entire count to the version.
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

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- The input count is written immediately after the version word. -/
def countStream (body : TxBody) (method : UInt8) : List UInt8 :=
  Codec.encode body.version ++ CompactSize.encode (UInt64.ofNat (inputCount body method))

/-- The measured invocation supplies all no-growth and threshold
hypotheses from the selected body's original input bound. -/
theorem InputCountCall.entry (call : InputCountCall (inputCount tx.body method) s t)
    (ctx : WireBody baseMem tx i h sig method ptr t.mem) (limits : TxLimits tx.body) :
    CompactEntry inputCountSP (btcdRV64TxEncodeBodyBase + 258) (inputCount tx.body method) t := by
  have bound := (inputCount_bounds (method := method) ctx.data.valid limits).2
  exact ⟨call.pc, ⟨call.link, by decide⟩, call.caller, call.writer,
    ⟨call.args.1, call.args.2, lt_of_le_of_lt bound (by decide)⟩, call.slice, by decide⟩

/-- The measured call returns nil with the exact count prefix in the
stream. All future input fields are retained for each private reply. -/
theorem InputCountCall.transmit (call : InputCountCall (inputCount tx.body method) s t)
    (ctx : WireBody baseMem tx i h sig method ptr t.mem) (limits : TxLimits tx.body)
    (ready : WireWriter t.mem (Codec.encode tx.body.version)) (scratch : Memory) :
    ∃ v, CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
        (btcdRV64TxEncodeBodyBase + 258) (inputCount tx.body method) t v ∧
      WireBody baseMem tx i h sig method ptr v.mem ∧ WireWriter v.mem
        (countStream tx.body method) := by
  have len : (Codec.encode tx.body.version).length = 4 := encodeBitVecLE_length _ _
  obtain ⟨v, run⟩ := (call.entry ctx limits).transmit ready (by rw [len]; decide) scratch
  exact ⟨v, run, run.restore ctx limits, run.writer⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
