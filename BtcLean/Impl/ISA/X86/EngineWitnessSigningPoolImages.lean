import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashImages

/-!
  # Linked serializer helpers and the initialized buffer pool

  Checked claims:
  * The selected layout supplies six helpers, two type records and two dispatch entries.
  * The fixture assumes a nonzero channel after Go initialization.
  * Protected writes preserve these symbols and the channel handle.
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

/-- The verifier mapping contains the linked channel images. -/
theorem poolPlacedIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m channelImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inl (List.mem_append_left _ (List.mem_append_left _ mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The selected caller installs both the channel and the helper group. -/
theorem poolPlaced (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) channelImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  exact poolPlacedIn all

/-- Five file-backed symbols and a separate startup field occupy the
measured locations in one memory. -/
structure PoolImages (m : Memory) : Prop where
  /-- Every linked symbol is protected and readable in full. -/
  symbol : ∀ {base : Word} {data : Array (BitVec 8)} (j : Nat),
    channelImages[j]? = some (.image base data) →
      Loaded live old m base data (UserSpan permissions.readable base data.size)
  /-- This field is the value supplied by the initialized fixture. -/
  channel : readLE m btcdAMD64BinarySerializer 8 = SerializerChannel.channel

/-- The segment loads give the ten mappings and the actual channel word. -/
theorem PoolImages.initial (images : Segment.Installed m channelImages) : PoolImages m := by
  refine ⟨?_, images.readField (i := 10) rfl⟩
  intro a data j idx
  have all : channelImages.all (fun s => decide (0x400000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x1000000)) = true := by decide +kernel
  have fit : 0x400000 ≤ a.toNat ∧ a.toNat + data.size ≤ 0x1000000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  exact ⟨images.mapped idx, readable (by omega), high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩

/-- Every live byte, including the initialized global, is preserved
across changes outside the loaded group. -/
theorem PoolImages.after (images : PoolImages m)
    (keep : Core.Heap.Preserved live old 296 m heap) : PoolImages heap :=
  ⟨fun j idx => (images.symbol j idx).after keep, (keep _ _ (high (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans images.channel⟩

/-- The installed handle differs from the zero BSS contents. -/
theorem PoolImages.initialized (images : PoolImages m) :
    readLE m btcdAMD64BinarySerializer 8 ≠ 0 := by
  rw [images.channel]
  exact SerializerChannel.addresses.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
