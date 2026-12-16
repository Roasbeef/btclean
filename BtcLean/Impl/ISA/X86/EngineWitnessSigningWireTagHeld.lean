import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagReady
import BtcLean.Impl.ISA.X86.ExecuteWireTagPut

/-!
  # Retaining the x86-64 method allocation

  Checked claims:
  * The upper interface pairs, writer and the two allocation fields survive lower writes.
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

/-- The fast encoder uses 200 bytes below the pushed +177 link. -/
def fastSP : Word := tagSP - 208

/-- The outer binary writer now holds both the size and the
fresh pointer required by the later SHA call. -/
structure TagHeld (origin : Memory) (p : Permissions) (method : UInt8)
    (prior : List UInt8) (m : Memory) : Prop where
  /-- All methods and the complete transaction stream are available. -/
  data : ReleaseData origin m prior
  /-- The outer two callers retain their original fields. -/
  upper : CallbackSlots m
  /-- The tag pointer is still backed by the four granted bytes. -/
  fresh : Allocated p tagKeep (tagSP - 8) tagPtr 4
  /-- Both the writer and value interfaces are retained. -/
  slots : TagSlots method m
  /-- The writer saved the measured size. -/
  count : readLE m (tagSP + 80) 8 = 4
  /-- The writer saved the actual granted pointer. -/
  ptr : readLE m (tagSP + 192) 8 = tagPtr

/-- A lower frame does not overlap the measured size, pointer or
any of the higher caller words. -/
theorem TagHeld.stack (state : TagHeld origin p method prior m) (frame : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ (tagSP + 80).toNat) :
    TagHeld origin p method prior heap := by
  have keep {a : Word} (start : (tagSP + 80).toNat ≤ a.toNat)
      (bound : a.toNat + 8 ≤ 2 ^ 64) : readLE heap a 8 = readLE m a 8 :=
    frame _ _ (separate (hi.trans (by decide)) bound (.inl (hi.trans start)))
  exact ⟨state.data.stack frame lo (hi.trans (by decide)),
    state.upper.keep frame (hi.trans (by decide)), state.fresh,
    state.slots.keep frame (hi.trans (by decide)), (keep (by decide) (by decide)).trans state.count,
    (keep (by decide) (by decide)).trans state.ptr⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
