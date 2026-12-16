import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireUpdate
import BtcLean.Impl.ISA.RV64.ExecuteWireWordReturn

/-!
  # Keeping the RV64 input and caller across the four-byte write

  Checked claims:
  * The common scratch extent protects all active slots and the transaction.
  * A four-byte word leaves the rest of the eight-byte allocation undisturbed.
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

/-- A change within the scratch slice leaves the effective input,
outgoing cursor and earlier signing data intact. -/
theorem InputHeld.buffered (held : InputHeld baseMem tx i h sig method ptr n m)
    (frame : Framed m heap buffer 8) : InputHeld baseMem tx i h sig method ptr n heap := by
  have data : BodyFrame m heap := fun a k _ safe => frame a k safe
  refine held.after data.kept ?_ (frame _ _ (separate (by decide) (by decide) (by decide)))
    (data.transaction held.ctx.space.bounds held.ctx.size held.ctx.source held.ctx.data)
  intro a k _ hi
  exact frame _ _ (separate (by decide) (hi.trans hashPtr.isLt.le)
    (.inr (hi.trans (by decide))))

/-- Both scratch forms use only the low half of the buffer. -/
theorem wireWord_frame (m : Memory) (v : UInt32) :
    Framed m (versionBytes m buffer v.toBitVec) buffer 8 := by
  intro a k safe
  exact versionBytes_frame _ _ a k (fun j hj => Nat.le_trans (by decide) (safe j hj))

/-- Every input frame slot survives a write inside the scratch allocation. -/
theorem wireInput_buffered (saved : WireInputSlots m dst)
    (frame : Framed m heap buffer 8) : WireInputSlots heap dst := by
  unfold WireInputSlots
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact saved

/-- Both outpoint links and the prior digest remain available
after the scratch buffer has received the four index bytes. -/
theorem PointLive.buffered (live : PointLive baseMem tx i h sig method ptr n prior m)
    (frame : Framed m heap buffer 8) : PointLive baseMem tx i h sig method ptr n prior heap := by
  refine ⟨live.held.buffered frame, live.ready.buffered frame, ?_,
    wireInput_buffered live.input frame⟩
  unfold WirePointSlots
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact live.point

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
