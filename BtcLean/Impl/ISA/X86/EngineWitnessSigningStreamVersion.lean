import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamGrant

/-!
  # The version writer caller is preserved

  Checked claims:
  * All measured spill slots, both links and the delayed
    release survive the chosen SHA service.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}


/-- The first call's only possible writes above the callee stack
are its four spill words and the live digest. -/
abbrev VersionEffect (m heap : Memory) : Prop :=
  StreamFrame m heap versionSP hashPtr

/-- The observed request and its successful reply give the precise
footprint relative to the live caller. -/
theorem VersionAt.effect {v : UInt32} (state : VersionAt method v q d)
    (reply : ShaWriteGrant scratch (btcdAMD64TxEncodeBodyBase + 139) [] (Codec.encode v) d t) :
    VersionEffect d.mem t.mem := by
  have held := reply.frame
  rw [state.call.caller.1, state.call.args.1] at held
  exact held

/-- The complete effect fits the stack and object bounds used
throughout the driver. -/
theorem VersionEffect.driver (frame : VersionEffect m heap) : HashFrame m heap 392 := by
  intro a n stack area
  exact frame _ _ (stack.storeField 0 _ (by decide))
    (stack.storeField (shaScratch bodySP) 32 (by decide))
    (area.storeField 0 120 (by decide))

/-- The link between the spill areas and the higher caller's version,
transaction and writer slots remain in place. -/
theorem VersionEffect.saved (frame : VersionEffect m heap) (fields : BodySlots m) :
    BodySlots heap := by
  unfold BodySlots
  unfold VersionEffect StreamFrame at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact fields

/-- The two scratch copies, closure and active bit lie above every
writer spill and remain intact. -/
theorem VersionEffect.active (frame : VersionEffect m heap) (defer : ActiveDefer m) :
    ActiveDefer heap := by
  unfold ActiveDefer
  unfold VersionEffect StreamFrame at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact defer

/-- The outer stack slots and original four-byte signing method
remain intact as well. -/
theorem VersionEffect.slots (frame : VersionEffect m heap) (slots : SerializerSlots method m) :
    SerializerSlots method heap := by
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame _ _]
    exact slots.upper
  all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))]
  exacts [slots.saved, slots.link, slots.tx, slots.table, slots.receiver, slots.protocol,
    slots.mode, slots.tag]

/-- The method slot remains in place for later writes. -/
theorem VersionEffect.target (frame : VersionEffect m heap) :
    readLE heap (writerPtr + 24) 8 = readLE m (writerPtr + 24) 8 :=
  frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
