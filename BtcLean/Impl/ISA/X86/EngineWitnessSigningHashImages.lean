import BtcLean.Impl.ISA.X86.EngineWitnessSigningSerializer
import BtcLean.Impl.ISA.X86.EngineWitnessSigningReadOnly
import BtcLean.Impl.ISA.ShaTypeInfo
import BtcLean.Impl.ISA.WriterInfo

/-!
  # The hash driver in the original signing fixture

  Checked claims:
  * Each linked symbol is readable and permanently outside the
    caller's stores. The initial cache consists of three zero words.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment high)

variable {hash sig h : List UInt8} {signature key : Script.Token}

/-- The verifier mapping contains the linked driver images. -/
theorem driverInstalledIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m driverImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr mem))))))))))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The digest methods, allocation types, assertion and initial
cache are installed in the actual verification memory. -/
theorem driverInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) driverImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  exact driverInstalledIn all

/-- The code and descriptors remain mapped. The cache mask and its
first type and table entries receive their initial zero values. -/
structure DriverImages (m : Memory) : Prop where
  /-- Every linked symbol is protected and readable in full. -/
  symbol : ∀ {base : Word} {data : Array (BitVec 8)} (j : Nat),
    driverImages[j]? = some (.image base data) →
      Loaded live old m base data (UserSpan permissions.readable base data.size)
  /-- The initial lookup has one slot and no cached answer. -/
  cache : readLE m btcdAMD64EmptyAssertCache 8 = 0 ∧
    readLE m (btcdAMD64EmptyAssertCache + 8) 8 = 0 ∧
    readLE m (btcdAMD64EmptyAssertCache + 16) 8 = 0

/-- The complete table supplies all loaded resources and the initial cache. -/
theorem DriverImages.initial (images : Segment.Installed m driverImages) : DriverImages m := by
  refine ⟨?_, images.readField (i := 10) rfl, images.readField (i := 11) rfl,
    images.readField (i := 12) rfl⟩
  intro a data j idx
  have all : driverImages.all (fun s => decide (0x400000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x1000000)) = true := by decide +kernel
  have fit : 0x400000 ≤ a.toNat ∧ a.toNat + data.size ≤ 0x1000000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  exact ⟨images.mapped idx, readable (by omega), high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩

/-- Preserving all original live bytes outside the constructor frame
keeps each driver symbol and all three starting cache words. -/
theorem DriverImages.after (images : DriverImages m)
    (keep : Core.Heap.Preserved live old 296 m heap) : DriverImages heap := by
  refine ⟨fun j idx => (images.symbol j idx).after keep, ?_⟩
  obtain ⟨mask, concrete, tab⟩ := images.cache
  exact ⟨(keep _ _ (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans mask,
    (keep _ _ (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans concrete,
    (keep _ _ (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans tab⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
