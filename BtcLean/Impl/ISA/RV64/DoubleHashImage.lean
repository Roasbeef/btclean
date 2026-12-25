import BtcLean.Impl.ISA.PinnedMemory
import BtcLean.Impl.ISA.RV64.DoubleHashParts

/-!
  # The linked image of the RV64 double hash

  The double hash needs its code, its constants and the word that points to
  the pool of small buffers. The code and the constants are pinned bytes of the
  binary.

  Checked claims:
  * No two of the pinned ranges overlap, so they form one image.
  * With this image the resources that the double hash asks for exist, for every
    runtime.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The pinned ranges, each of them once. -/
def images : List (Word × Array (BitVec 8)) :=
  HashDriver.texts ++ Wire.texts ++ Wire.borrowTexts ++ Wire.deferTexts ++ Wire.fastTexts ++
    [(btcdRV64CalcSignatureHashFuncBase, btcdRV64CalcSignatureHashFunc),
      (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline),
      (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite),
      (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize)] ++ constantParts

private theorem sizes_apart : Pinned.Separate (Pinned.sizes images) := by
  decide +kernel

private theorem sizes_fit :
    ∀ a ∈ Pinned.sizes images, a.1 + a.2 ≤ btcdRV64BinarySerializer.toNat := by
  decide +kernel

/-- The memory that holds the pinned ranges. The value of the pool pointer
depends on the run. -/
def pinned (pool : Word → BitVec 8) : Word → BitVec 8 := Pinned.lookup images pool

/-- The resources of the double hash with the pinned image. -/
def linked (H : GoHeap) (pool : Word → BitVec 8) (e fee : Nat) : Service where
  depth := e + 624
  fee := H.charge 120 + fee + (H.charge 8 + H.charge 4) + fee + 1
  image x := (images.any (Pinned.within x)) = true ∨ (x - btcdRV64BinarySerializer).toNat < 8
  bytes := pinned pool

/-- The code and the constants of the double hash are pinned. -/
theorem parts {t : Word × Array (BitVec 8)} (mem : t ∈ codeParts ++ constantParts) :
    t ∈ images := by
  simp only [codeParts, Wire.closureTexts, Wire.encodeTexts, Wire.tagTexts, Wire.borrowTexts,
    Wire.deferTexts, Wire.texts, Wire.fastTexts, List.cons_append, List.nil_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [images, Wire.borrowTexts, Wire.deferTexts, Wire.texts, Wire.fastTexts,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem image {H : GoHeap} {pool : Word → BitVec 8} {e fee : Nat}
    {t : Word × Array (BitVec 8)} (mem : t ∈ codeParts ++ constantParts) :
    Span (linked H pool e fee).image t.1 t.2.size ∧
      Mapped t.1 t.2 (linked H pool e fee).bytes := by
  have mem := parts mem
  have fits : t.1.toNat + t.2.size ≤ btcdRV64BinarySerializer.toNat :=
    sizes_fit (t.1.toNat, t.2.size) (List.mem_map_of_mem mem)
  have low : btcdRV64BinarySerializer.toNat < 2 ^ 64 := btcdRV64BinarySerializer.isLt
  exact ⟨⟨by omega, fun i hi =>
    .inl (List.any_eq_true.mpr ⟨t, mem, Pinned.inside (by omega) hi⟩)⟩,
    Pinned.mapped sizes_apart mem (by omega)⟩

/-- The pinned image and these resources cover the double hash. Only execute
permission for the code is left to assume. -/
theorem linked_covers {p : Permissions} {H : GoHeap} {pool : Word → BitVec 8} {e fee : Nat}
    (code : ∀ t ∈ codeParts, TextAccess p t.1 t.2.size) :
    Covers p H (linked H pool e fee) e fee where
  deep := le_rfl
  fee := Nat.le_succ _
  some := Nat.succ_pos _
  code t mem := ⟨code t mem, image (List.mem_append_left _ mem)⟩
  constants t mem := image (List.mem_append_right _ mem)
  cell := by
    refine ⟨by decide, fun i hi => .inr ?_⟩
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.RV64.Digest
