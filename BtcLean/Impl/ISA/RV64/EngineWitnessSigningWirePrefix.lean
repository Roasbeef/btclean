import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireVariableLive

/-!
  # Preserving the stack across the script length write

  Checked claims:
  * The actual compact response preserves both earlier caller words.
  * All three script slots still describe the same edited bytes.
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

/-- A count transmission retains the live script record, updates the
stream with that CompactSize and preserves both callers. -/
theorem VariableLive.counted (live : VariableLive baseMem tx i h sig method ptr n prior u.mem)
    (update : CompactUpdate scratch prior wireLengthSP (btcdRV64WriteVarBytesBufBase + 86)
      live.held.item.scriptSig.code.val.length u v) :
    VariableLive baseMem tx i h sig method ptr n
      (prior ++ CompactSize.encode (UInt64.ofNat live.held.item.scriptSig.code.val.length))
      v.mem := by
  have above : WireAbove u.mem v.mem (wireLengthSP.toNat + 88) := update.above
  have data := update.data live.held.ctx.space.bounds live.held.ctx.source live.held.ctx.data
  have held := live.held.after (heap := v.mem) update.kept
    (fun lo hi => above (le_trans (by decide) lo) hi) (above (by decide) (by decide)) data
  refine ⟨held, update.writer, ?_, ?_⟩
  · unfold WireInputSlots
    simp (disch := decide) only [above.read]
    exact live.input
  have link : readLE v.mem (wireVariableSP + 0) 8 =
      readLE u.mem (wireVariableSP + 0) 8 := update.links.2
  change VariableSlots v.mem (wireScriptAddress i n method ptr)
    (word live.held.item.scriptSig.code.val.length) (wireScriptCapacity i n method)
  unfold VariableSlots
  simp (disch := decide) only [above.read, link]
  exact live.slots

/-- A compact count for the measured script fits after any outpoint
prefix and consumes at most the three bytes supported by this caller. -/
theorem InputHeld.prefixRoom (held : InputHeld baseMem tx i h sig method ptr n m) :
    held.outpoint.length + 3 < 2 ^ 64 := by
  have len : (Codec.encode held.item.prevout.vout).length = 4 := encodeBitVecLE_length _ _
  rw [InputHeld.outpoint, List.length_append, List.length_append, len,
    held.item.prevout.txid.property]
  have := held.room
  omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
