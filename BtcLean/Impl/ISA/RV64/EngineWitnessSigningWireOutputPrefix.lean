import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputVariable

/-!
  # The measured output script length in the RV64 stream

  Checked claims:
  * The script header survives the count writer.
  * Count and caller links agree for every measured CompactSize width.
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
theorem OutputVariableLive.counted (live : OutputVariableLive baseMem tx i h sig method ptr
    n prior u.mem)
    (update : WireCountUpdate scratch prior wireLengthSP (btcdRV64WriteVarBytesBufBase + 86)
      live.held.item.scriptPubKey.code.val.length u v) :
    OutputVariableLive baseMem tx i h sig method ptr n
      (prior ++ CompactSize.encode (UInt64.ofNat live.held.item.scriptPubKey.code.val.length))
      v.mem := by
  have above : WireAbove u.mem v.mem (wireLengthSP.toNat + 88) := update.above
  have data := update.data live.held.ctx.space.bounds live.held.ctx.source live.held.ctx.data
  have held := live.held.after (heap := v.mem) update.kept
    (fun lo hi => above (le_trans (by decide) lo) hi) (above (by decide) (by decide)) data
  refine ⟨held, update.writer, ?_, ?_⟩
  · unfold OutputSlots
    simp (disch := decide) only [above.read]
    exact live.output
  have link : readLE v.mem (wireVariableSP + 0) 8 =
      readLE u.mem (wireVariableSP + 0) 8 := update.links.2
  change OutputVariableSlots v.mem (outputSource tx.body i n method)
    (word live.held.item.scriptPubKey.code.val.length)
  unfold OutputVariableSlots
  simp (disch := decide) only [above.read, link]
  exact live.slots

/-- All the preceding input and output bytes and the current amount
fit the SHA counter with room for a five-byte script length. -/
theorem OutputHeld.prefixRoom (held : OutputHeld baseMem tx i h sig method ptr n m) :
    (SerializerOutputs.bytes held.ctx.effective n ++ Codec.encode held.item.value).length + 5 <
      2 ^ 64 := by
  have len : (Codec.encode held.item.value).length = 8 := encodeBitVecLE_length _ _
  rw [List.length_append, len]
  have := held.room
  omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
