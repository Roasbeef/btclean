import BtcLean.Impl.ISA.X86.InterpreterEvalNumber
import BtcLean.Impl.ISA.X86.ScriptHashLoaded
import BtcLean.Impl.ISA.X86.ScriptHashLoadedFree
import BtcLean.Impl.ISA.X86.ThrowSpendLibrary

/-!
  # The exception tables in the concrete memory on x86-64

  The loader of the P2SH proofs lacks the code and the tables that only an
  exception uses. Here the caller supplies them at their linked addresses.

  Checked claims:
  * `throwing`: this memory meets all conditions of `Throwing`, whatever else
    the caller puts under the parts.
  * `throwing_exists`: there is an allocator, records of the exception
    runtime and a library with which the assumption about exceptions holds
    together with all other assumptions about EvalScript's surroundings.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.SecpParse (pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Interpreter (Services ThrowCode Throwing)
open Verify.SequencePool (permissions executable readable)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {F : Flight H} {lib : Library} {m : Memory}
  {empty : Bool} {sig pk : List UInt8} {a : Word} {image : Array (BitVec 8)}

/-- The code, the text and the tables of an exception in the order of their
addresses. -/
def throwParts : List Segment :=
  [.image ThrowCode.cold.base ThrowCode.cold.image,
    .image ThrowCode.dispose.base ThrowCode.dispose.image,
    .image ThrowCode.text.base ThrowCode.text.image,
    .image coreAMD64NumberTextBase coreAMD64NumberText,
    .image coreAMD64FrameCommonBase coreAMD64FrameCommon,
    .image coreAMD64NumberFrameBase coreAMD64NumberFrame,
    .image coreAMD64EvalFrameBase coreAMD64EvalFrame,
    .image coreAMD64NumberHandlersBase coreAMD64NumberHandlers,
    .image coreAMD64EvalHandlersBase coreAMD64EvalHandlers]

/-- The caller's memory with these parts. -/
def thrown (m : Memory) : Memory := Segment.loadWith m throwParts

/-- The parts do not overlap. -/
private theorem throwOrdered : Segment.ordered 0 throwParts = true := by decide +kernel

/-- Their addresses. -/
private def throwRanges : List (Nat × Nat) :=
  throwParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

private theorem throwFree : Free throwRanges := by decide +kernel

/-- All parts lie below the transaction. -/
private theorem throwPlace : ∀ s ∈ throwParts,
    0x2a000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x2400000 := by decide +kernel

/-- Bytes below the parts and bytes from the transaction on stay. -/
theorem thrown_kept (away : a.toNat < 0x2a000 ∨ 0x2400000 ≤ a.toNat) : thrown m a = m a :=
  Segment.outsideWith fun s mem => by
    have place := throwPlace s mem
    rw [BitVec.toNat_sub]
    omega

/-- Each part is in memory after the loader has run. -/
private theorem part (small : pk.length ≤ 10000) (listed : Segment.image a image ∈ throwParts) :
    Mapped a image (memory (carried (thrown m)) empty sig pk) := by
  intro j lt
  have place := throwPlace _ listed
  change 0x2a000 ≤ a.toNat ∧ a.toNat + image.size ≤ 0x2400000 at place
  have at_ : (a + word j).toNat = a.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact (free_of throwFree small (List.mem_map_of_mem listed) (at_ ▸ Nat.le_add_right _ _)
    (at_ ▸ Nat.add_lt_add_left lt _)).trans (Segment.installedWith throwOrdered listed j lt)

/-- The part is data of the program. -/
private theorem constant (small : pk.length ≤ 10000)
    (held : Reserved H (memory (carried (thrown m)) empty sig pk))
    (listed : Segment.image a image ∈ throwParts) :
    Constant permissions H stack (memory (carried (thrown m)) empty sig pk) a image := by
  have place := throwPlace _ listed
  change 0x2a000 ≤ a.toNat ∧ a.toNat + image.size ≤ 0x2400000 at place
  exact ⟨part small listed, readable (by omega), held.owned (by omega),
    apart (.inr (by omega)) (by omega)⟩

/-- An exception finds its code and its tables in this memory. -/
theorem throwing (cover : lib.Covers (throwLibrary H F)) (small : pk.length ≤ 10000)
    (held : Reserved H (memory (carried (thrown m)) empty sig pk)) :
    Throwing permissions H F lib stack (memory (carried (thrown m)) empty sig pk) where
  cover := cover
  linked k := by
    refine ⟨part small (by cases k <;> simp [throwParts]), ?_⟩
    cases k <;> exact executable (by decide +kernel) (by decide +kernel)
  text := constant small held (by simp [throwParts])
  tables := by
    have listed : ∀ e ∈ throwTables, ∀ i ∈ e.images,
        Segment.image (BitVec.ofNat 64 i.1) i.2 ∈ throwParts := by
      intro e mem i mem'
      simp only [throwTables, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [Unwind.Entry.images, List.mem_cons, List.not_mem_nil, or_false] at mem' <;>
        rcases mem' with rfl | rfl | rfl
      · exact List.mem_of_getElem? (i := 5) rfl
      · exact List.mem_of_getElem? (i := 4) rfl
      · exact List.mem_of_getElem? (i := 7) rfl
      · exact List.mem_of_getElem? (i := 6) rfl
      · exact List.mem_of_getElem? (i := 4) rfl
      · exact List.mem_of_getElem? (i := 8) rfl
    exact fun e mem i mem' => constant small held (listed e mem i mem')

/-- All assumptions about the surroundings of EvalScript hold together. The
allocator grants up to 1024 requests. -/
theorem throwing_exists (m : Memory) (empty : Bool) (sig : List UInt8)
    (small : pk.length ≤ 10000) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Throwing permissions H F lib stack (memory (carried (thrown m)) empty sig pk) ∧
      Services permissions H lib stack (memory (carried (thrown m)) empty sig pk) pointBytes
        pairBytes ∧
      ∀ k ≤ 1024, H.room (memory (carried (thrown m)) empty sig pk) k := by
  let base := memory (carried (thrown m)) empty sig pk
  obtain ⟨F, lib, raise, heap, sha, secp, ripemd, compare⟩ :=
    slotThrowLibrary_covers (blank := base) (encode := pointBytes) (pair := pairBytes) arenaData
      (by decide) (by decide) (by decide)
  refine ⟨_, F, lib, throwing raise small (arenaReserved _),
    services ⟨heap, sha, secp, ripemd, compare⟩ faithful_example (arenaReserved _) small,
    fun k few => ?_⟩
  change k ≤ (SlotHeap.free base arena base).card
  rwa [SlotHeap.free_blank]

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
