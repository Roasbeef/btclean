import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyStack

/-!
  # The live defer and incoming encoder fields

  Checked claims:
  * The caller retains both saved slice copies and the release
    pointer while reloading all five arguments.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- The live closure records the linked wrapper, the actual pool
and a second 8/8 slice identical to the encoder's current one. -/
def ActiveDefer (m : Memory) : Prop :=
  readLE m (serializerSP + 63) 1 = 1 ∧
  readLE m (serializerSP + 80) 8 = btcdAMD64TxEncodeDeferBase ∧
  readLE m (serializerSP + 88) 8 = channel ∧
  readLE m (serializerSP + 96) 8 = buffer ∧
  readLE m (serializerSP + 104) 8 = 8 ∧ readLE m (serializerSP + 112) 8 = 8 ∧
  readLE m (serializerSP + 120) 8 = buffer ∧
  readLE m (serializerSP + 128) 8 = 8 ∧ readLE m (serializerSP + 136) 8 = 8 ∧
  readLE m (serializerSP + 144) 8 = serializerSP + 80

/-- All ten fields follow from the stores, even after the call
pushes its new return address. -/
theorem serializerStack_defer (m : Memory) : ActiveDefer (serializerStack m) := by
  dsimp only [ActiveDefer, serializerStack, serializerActive, serializerArmMem,
    serializerCapture, serializerDeferMem, serializerHeader]
  constructor
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    simp [readLE, storeLE]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, Scan.read_eight, and_self]

/-- The release setup leaves all earlier slots readable before
the body call. -/
theorem SerializerSlots.active (prior : SerializerSlots method m) :
    SerializerSlots method (serializerActive m) := by
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [serializerActive_frame _ _ _]
    exact prior.upper
  all_goals rw [serializerActive_frame _ _ _ (separate (by decide) (by decide) (by decide))]
  exacts [prior.saved, prior.link, prior.tx, prior.table, prior.receiver, prior.protocol,
    prior.mode, prior.tag]

/-- The body call also preserves all of those slots. -/
theorem SerializerSlots.pushed (prior : SerializerSlots method m) :
    SerializerSlots method (serializerStack m) := by
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [serializerStack_frame _ _ _]
    exact prior.upper
  all_goals rw [serializerStack_frame _ _ _ (separate (by decide) (by decide) (by decide))]
  exacts [prior.saved, prior.link, prior.tx, prior.table, prior.receiver, prior.protocol,
    prior.mode, prior.tag]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
