import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagGrant

/-!
  # Isolating the four signing-method bytes

  Checked claims:
  * The method buffer does not overlap the original writer, its linked code or either caller.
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

variable {sp : Word} {origin : Memory}

/-- An update to the method buffer leaves the original stream state,
the selected writer and all the loaded code and descriptors intact. -/
theorem ReleaseData.methodBytes (data : ReleaseData origin m prior)
    (effect : Framed m heap tagPtr 4) : ReleaseData origin heap prior := by
  have frame : HashFrame m heap 452 :=
    fun a k _ gap => effect a k (gap.storeField 448 4 (by decide))
  have kept := frame.kept (by decide)
  exact ⟨⟨SigningSerial.after data.ready.linked kept, data.ready.methods.after kept,
    (effect _ _ (separate (by decide) (by decide) (by decide))).trans data.ready.guard,
    (effect _ _ (separate (by decide) (by decide) (by decide))).trans data.ready.table,
    data.ready.stream.after effect (separate (by decide) (by decide) (by decide))⟩,
    data.pool.after kept, data.code.after kept,
    fun a k stack ptr => (frame a k stack ptr).trans (data.history a k stack ptr)⟩

/-- Slots in either caller end below the newly allocated method bytes. -/
theorem methodBytes_slots (effect : Framed m heap tagPtr 4)
    (upper : CallbackSlots m) (slots : TagSlots method m) :
    CallbackSlots heap ∧ TagSlots method heap := by
  have keep {a : Word} {k : Nat} (lo : a.toNat + k ≤ tagPtr.toNat) :
      readLE heap a k = readLE m a k :=
    effect _ _ (separate (by decide) (lo.trans tagPtr.isLt.le) (.inr lo))
  unfold CallbackSlots TagSlots
  simp (disch := decide) only [keep]
  exact ⟨upper, slots⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
