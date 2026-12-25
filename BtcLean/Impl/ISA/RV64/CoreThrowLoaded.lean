import BtcLean.Impl.ISA.RV64.CoreScriptHashLoaded
import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedFree
import BtcLean.Impl.ISA.RV64.CoreThrowSpendLibrary
import BtcLean.Impl.ISA.RV64.CoreThrowing

/-!
  # The exception tables in the concrete memory on RV64

  The loader of the P2SH proofs lacks the code and the tables that only an
  exception uses. Here the caller supplies them at their linked addresses.

  Checked claims:
  * `throwing`: this memory meets all conditions of `Throwing`, whatever else
    the caller puts under the parts.
  * `throwing_exists`: there is an allocator, records of the exception
    runtime and a library with which the assumption about exceptions holds
    together with all other assumptions about EvalScript's surroundings.
  * `thrown_kept`: the parts leave the caller's own objects and the
    transaction alone.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.SecpParse (pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Services)
open CoreSpend (Constant Data ThrowCode Throwing throwLibrary throwTables)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {F : Flight H} {lib : Library} {m : Memory}
  {empty : Bool} {sig pk : List UInt8} {a x : Word} {image : Array (BitVec 8)}

/-- The code, the text and the tables of an exception in the order of their
addresses. -/
def throwParts : List Segment :=
  [.image ThrowCode.dispose.base ThrowCode.dispose.image,
    .image ThrowCode.text.base ThrowCode.text.image,
    .image coreRV64NumberTextBase coreRV64NumberText,
    .image coreRV64FrameCommonBase coreRV64FrameCommon,
    .image coreRV64NumberFrameBase coreRV64NumberFrame,
    .image coreRV64EvalFrameBase coreRV64EvalFrame,
    .image coreRV64NumberHandlersBase coreRV64NumberHandlers,
    .image coreRV64EvalHandlersBase coreRV64EvalHandlers]

/-- The caller's memory with these parts. -/
def thrown (m : Memory) : Memory := Segment.loadWith m throwParts

/-- The parts do not overlap. -/
private theorem throwOrdered : Segment.ordered 0 throwParts = true := by decide +kernel

/-- Their addresses. -/
private def throwRanges : List (Nat × Nat) :=
  throwParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

private theorem throwFree : Free throwRanges := by decide +kernel

/-- All parts lie in the low part of the memory. -/
private theorem throwPlace : ∀ s ∈ throwParts,
    0x60000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- The stack, the script objects and the transaction stay as they are. -/
theorem thrown_kept (away : x.toNat < 0x60000 ∨ 0x1000000 ≤ x.toNat) : thrown m x = m x :=
  Segment.outsideWith fun s listed => by
    have := throwPlace s listed
    rw [BitVec.toNat_sub]
    omega

/-- Each part is in memory after the loader has run. -/
private theorem part (small : pk.length ≤ 10000) (listed : Segment.image a image ∈ throwParts) :
    Mapped a image (memory (thrown m) empty sig pk) := by
  intro j lt
  have place := throwPlace _ listed
  change 0x60000 ≤ a.toNat ∧ a.toNat + image.size ≤ 0x1000000 at place
  have at_ : (a + word j).toNat = a.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact (free_of throwFree small (List.mem_map_of_mem listed) (at_ ▸ Nat.le_add_right _ _)
    (at_ ▸ Nat.add_lt_add_left lt _)).trans (Segment.installedWith throwOrdered listed j lt)

/-- The part is data of the program. -/
private theorem part_constant (small : pk.length ≤ 10000)
    (held : Reserved H (memory (thrown m) empty sig pk))
    (listed : Segment.image a image ∈ throwParts) :
    Constant permissions H stack (memory (thrown m) empty sig pk) a image := by
  have place := throwPlace _ listed
  change 0x60000 ≤ a.toNat ∧ a.toNat + image.size ≤ 0x1000000 at place
  exact ⟨part small listed, readable (by omega), held.owned (by omega),
    apart (.inr (by omega)) (by omega)⟩

/-- An exception finds its code and its tables in this memory. -/
theorem throwing (cover : lib.Covers (throwLibrary H F)) (small : pk.length ≤ 10000)
    (held : Reserved H (memory (thrown m) empty sig pk)) :
    Throwing permissions H F lib stack (memory (thrown m) empty sig pk) where
  cover := cover
  linked k := by
    refine ⟨part small (by cases k <;> simp [throwParts]), throwExecutable ?_ ?_⟩
    · cases k <;> simp [throwCodes, ThrowCode.base, ThrowCode.image]
    · cases k <;> decide +kernel
  text := part_constant small held (by simp [throwParts])
  tables := by
    have listed : ∀ e ∈ throwTables, ∀ i ∈ e.images,
        Segment.image (BitVec.ofNat 64 i.1) i.2 ∈ throwParts := by
      intro e mem i mem'
      simp only [throwTables, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [Unwind.Entry.images, List.mem_cons, List.not_mem_nil, or_false] at mem' <;>
        rcases mem' with rfl | rfl | rfl
      · exact List.mem_of_getElem? (i := 4) rfl
      · exact List.mem_of_getElem? (i := 3) rfl
      · exact List.mem_of_getElem? (i := 6) rfl
      · exact List.mem_of_getElem? (i := 5) rfl
      · exact List.mem_of_getElem? (i := 3) rfl
      · exact List.mem_of_getElem? (i := 7) rfl
    exact fun e mem i mem' => part_constant small held (listed e mem i mem')

/-- All assumptions about the surroundings of EvalScript hold together. The
allocator grants up to `2 ^ 24` requests. -/
theorem throwing_exists (m : Memory) (empty : Bool) (sig : List UInt8)
    (small : pk.length ≤ 10000) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Throwing permissions H F lib stack (memory (thrown m) empty sig pk) ∧
      Services permissions H lib stack (memory (thrown m) empty sig pk) pointBytes pairBytes ∧
      ∀ k ≤ 2 ^ 24, H.room (memory (thrown m) empty sig pk) k := by
  let base := memory (thrown m) empty sig pk
  obtain ⟨F, lib, raise, functions⟩ := outside_throwing base arenaData (by decide) (by decide)
    (by decide) pointBytes pairBytes
  refine ⟨_, F, lib, throwing raise small (arenaReserved _),
    services functions faithful_example (arenaReserved _) small, fun k few => ?_⟩
  change k ≤ (SlotHeap.free base arena base).card
  rwa [SlotHeap.free_blank]

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
