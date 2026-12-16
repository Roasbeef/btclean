import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferData

/-!
  # The saved x86-64 transaction encoder result

  Checked claims:
  * The two nil errors and the cleared release flag survive every lower frame.
  * The callback, driver and byte descriptor remain available.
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

variable {sp : Word}

/-- The deferred frame saves its BP just below the +348 return slot. -/
def releaseSP : Word := serializerSP - 56

/-- All of the outer words above offset 80 survive disarming the release. -/
theorem SerializerSlots.restore (slots : SerializerSlots method m) (frame : Framed m heap sp n)
    (hi : sp.toNat + n ≤ (serializerSP + 80).toNat) : SerializerSlots method heap := by
  have keep {a : Word} {k : Nat} (lo : (serializerSP + 80).toNat ≤ a.toNat)
      (bound : a.toNat + k ≤ hashPtr.toNat) :
      readLE heap a k = readLE m a k :=
    frame _ _ (separate (hi.trans (by decide)) (bound.trans hashPtr.isLt.le) (.inl (hi.trans lo)))
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := decide) only [keep]
    exact slots.upper
  all_goals rw [keep (by decide) (by decide)]
  exacts [slots.saved, slots.link, slots.tx, slots.table, slots.receiver, slots.protocol,
    slots.mode, slots.tag]

/-- The encoder keeps the two nil result words and its caller slots
above the active deferred call. -/
def ReleaseSlots (method : UInt8) (m : Memory) : Prop :=
  SerializerSlots method m ∧ readLE m (serializerSP + 63) 1 = 0 ∧
  readLE m (serializerSP + 64) 8 = 0 ∧ readLE m (serializerSP + 72) 8 = 0

/-- Lower stack writes leave the saved encoder results and all
higher caller data unchanged. -/
theorem ReleaseSlots.keep (slots : ReleaseSlots method m) (frame : Framed m heap sp n)
    (hi : sp.toNat + n ≤ serializerSP.toNat) : ReleaseSlots method heap := by
  refine ⟨slots.1.restore frame (hi.trans (by decide)), ?_, ?_, ?_⟩
  all_goals rw [frame _ _
    (separate (hi.trans serializerSP.isLt.le) (by decide) (.inl (hi.trans (by decide))))]
  exacts [slots.2.1, slots.2.2.1, slots.2.2.2]

/-- Disarming the release touches exactly the flag and two result slots. -/
theorem wireDisarm_frame (m : Memory) :
    Framed m (wireDisarm m serializerSP) (serializerSP + 63) 17 := by
  intro a k gap
  erw [wireDisarm, (gap.storeField 0 1 (by decide)).read_store,
    (gap.storeField 9 8 (by decide)).read_store, (gap.storeField 1 8 (by decide)).read_store]

/-- The reached disarm stores both nil words and clears only the flag. -/
theorem SerializerSlots.disarm (slots : SerializerSlots method m) :
    ReleaseSlots method (wireDisarm m serializerSP) := by
  refine ⟨slots.restore (wireDisarm_frame m) (by decide), ?_, ?_, ?_⟩
  · simp [wireDisarm, readLE, storeLE]
  · rw [wireDisarm, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      DisjointRead.read_store (separate (by decide) (by decide) (by decide)), readLE_store64]
  rw [wireDisarm, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
