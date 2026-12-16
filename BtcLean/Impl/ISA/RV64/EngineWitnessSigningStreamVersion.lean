import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamGrant

/-!
  # The RV64 SHA writer preserves the transaction body

  Checked claims:
  * The writer preserves the code and both caller argument sets.
  * The scheduled release and live writer method remain intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

/-- The writer can use the lower stack, four argument spills and its own record. -/
abbrev VersionEffect (m heap : Memory) : Prop := StreamFrame m heap bodySP hashPtr

/-- All three intervals are within the reserved driver ranges. -/
theorem VersionEffect.driver (frame : VersionEffect m heap) : HashFrame m heap := by
  intro x n stack area
  exact frame x n (stack.storeField 0 (bodySP.toNat - 0x7000) (by decide))
    (stack.storeField (bodySP.toNat - 0x7000 + 8) 32 (by decide)) area

/-- The saved version arguments begin above the possible writer spills. -/
theorem VersionEffect.saved (frame : VersionEffect m heap) (prior : BodySlots m) :
    BodySlots heap := by
  unfold BodySlots
  unfold VersionEffect StreamFrame at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact prior

/-- Both outer links and the encoder's five arguments survive the call. -/
theorem VersionEffect.slots (frame : VersionEffect m heap) (prior : SerializerSlots method m) :
    SerializerSlots method heap := by
  constructor
  all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))]
  exacts [prior.link, prior.outer, prior.tx, prior.table, prior.receiver, prior.protocol,
    prior.mode, prior.tag]

/-- The pending release retains its flag, target and two buffer slices. -/
theorem VersionEffect.active (frame : VersionEffect m heap) (prior : ActiveDefer m) :
    ActiveDefer heap := by
  unfold ActiveDefer
  unfold VersionEffect StreamFrame at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact prior

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
