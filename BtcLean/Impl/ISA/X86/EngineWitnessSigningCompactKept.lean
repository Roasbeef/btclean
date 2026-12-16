import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactReturn

/-!
  # Fields preserved across a CompactSize write

  Checked claims:
  * The wire writer footprint lies inside the existing driver frame.
  * Reads above the outgoing spills and below the digest retain their values.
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

/-- The cumulative driver frame preserves active transaction data. Its
smaller stack limit also protects the encoder slots below the driver. -/
structure WireFrame (m heap : Memory) (limit : Nat) : Prop where
  /-- The original transaction, including the allocated arrays, is untouched. -/
  driver : HashFrame m heap 392
  /-- The caller retains every word between the spill limit and the hash. -/
  upper : ∀ {a : Word} {k : Nat}, limit ≤ a.toNat → a.toNat + k ≤ hashPtr.toNat →
    readLE heap a k = readLE m a k

/-- Consecutive writes within the same bounds preserve the same fields. -/
theorem WireFrame.trans (left : WireFrame m heap n) (right : WireFrame heap scratch n) :
    WireFrame m scratch n :=
  ⟨fun a k h g => (right.driver a k h g).trans (left.driver a k h g),
    fun h g => (right.upper h g).trans (left.upper h g)⟩

/-- The count call's memory effects fit the count frame and the common
transmission buffer, with no stores to the live transaction. -/
theorem CompactSend.kept (sent : CompactSend sp n s t)
    (entry : CompactEntry sp link n s) : WireFrame s.mem t.mem (sp.toNat + 96) := by
  have lo := entry.room.1
  have hi := entry.room.2
  have bound : serializerSP.toNat ≤ 0x9000 := by decide
  have high : hashPtr.toNat ≤ buffer.toNat := by decide
  constructor
  · intro a k stack area
    have span : DisjointRead sp 96 a k := wireStackField stack (by omega) hi
    have lower : DisjointRead sp 8 a k := by simpa using span.storeField 0 8 (by decide)
    rw [sent.mem, compactPush, lower.read_store]
    erw [compactBytes_frame _ _ _ _ _ (area.storeField 384 8 (by decide)),
      compactSaved_frame _ _ _ _ _ _ _ _ (span.storeField 8 88 (by decide))]
  intro a k start finish
  have endAt := finish.trans hashPtr.isLt.le
  have span : DisjointRead sp 96 a k := separate (by omega) endAt (.inl start)
  have lower : DisjointRead sp 8 a k := by simpa using span.storeField 0 8 (by decide)
  rw [sent.mem, compactPush, lower.read_store]
  erw [compactBytes_frame _ _ _ _ _ (separate (by decide) endAt (.inr (finish.trans high))),
    compactSaved_frame _ _ _ _ _ _ _ _ (span.storeField 8 88 (by decide))]

/-- Neither private SHA scratch nor its four possible spills cross
the specified caller limit above the ordinary SHA frame. -/
theorem wireKept (frame : StreamFrame m heap sp hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat)
    (limit : sp.toNat + 40 ≤ n) : WireFrame m heap n := by
  refine ⟨wireEffect frame lo hi, ?_⟩
  intro a k start finish
  have endAt := finish.trans hashPtr.isLt.le
  have low : (0x7000 : Word).toNat + shaScratch sp = sp.toNat := by
    change 0x7000 + (sp.toNat - 0x7000) = _
    omega
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  exact frame _ _ (separate (by omega) endAt (.inl (by omega)))
    (separate (by omega) endAt (.inl (by omega)))
    (separate (by decide) endAt (.inr finish))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
