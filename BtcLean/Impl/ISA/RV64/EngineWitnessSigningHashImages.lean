import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWriter

/-!
  # The driver methods and cache in the signing fixture

  Checked claims:
  * All thirteen linked images and three cache words are installed.
  * Earlier changes to the transaction and stack leave them intact.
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

variable {sig : List UInt8}
/-- The verifier mapping contains the linked driver images. -/
theorem driverPlacedIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m driverImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ mem)))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))


/-- The driver methods and initial writer cache are installed at their
actual addresses in the selected transaction. -/
theorem driverPlaced (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn)
    (fits : Segment.ordered 0xf000 (verifierSegments ++ [.field 0x1000000 0x4000]) = true) :
    Segment.Installed (verifierMemory body i input sig h) driverImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound fits)
  exact driverPlacedIn all

/-- These thirteen file-backed images are accompanied by a mask,
type and table pointer for the initial empty assertion cache. -/
structure DriverImages (m : Memory) : Prop where
  /-- The complete driver group is readable at the original addresses. -/
  symbol : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    driverImages[j]? = some (.image base bytes) →
    Loaded live old m base bytes (Span permissions.readable base bytes.size)
  /-- The empty cache is installed as three zero words in the fixture. -/
  cache : readLE m btcdRV64EmptyAssertCache 8 = 0 ∧
    readLE m (btcdRV64EmptyAssertCache + 8) 8 = 0 ∧
    readLE m (btcdRV64EmptyAssertCache + 16) 8 = 0

/-- The disjoint segments supply every method and descriptor,
along with the starting cache data. -/
theorem DriverImages.initial (ok : Segment.Installed m driverImages) : DriverImages m := by
  refine ⟨?_, ok.readField (i := 13) rfl, ok.readField (i := 14) rfl,
    ok.readField (i := 15) rfl⟩
  intro a data j idx
  have all : driverImages.all (fun s => decide (0x10000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x1000000)) = true := by decide +kernel
  have fit : 0x10000 ≤ a.toNat ∧ a.toNat + data.size ≤ 0x1000000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  exact ⟨ok.mapped idx, readable (by omega), high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩

/-- Preserving the earlier live memory keeps all images and cache words. -/
theorem DriverImages.after (images : DriverImages m)
    (keep : Core.Heap.Preserved live old 296 m heap) : DriverImages heap := by
  refine ⟨fun j idx => (images.symbol j idx).after keep, ?_⟩
  obtain ⟨mask, concrete, tab⟩ := images.cache
  refine ⟨Eq.trans ?_ mask, Eq.trans ?_ concrete, Eq.trans ?_ tab⟩
  all_goals
    exact keep _ _ (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
