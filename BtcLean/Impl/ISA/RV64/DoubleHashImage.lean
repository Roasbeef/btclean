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
private def images : List (Word × Array (BitVec 8)) :=
  HashDriver.texts ++ Wire.texts ++ Wire.borrowTexts ++ Wire.deferTexts ++ Wire.fastTexts ++
    [(btcdRV64CalcSignatureHashFuncBase, btcdRV64CalcSignatureHashFunc),
      (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline),
      (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite),
      (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize)] ++ constantParts

/-- The addresses and sizes of the ranges. -/
private def sizes : List (Nat × Nat) := images.map fun t => (t.1.toNat, t.2.size)

private theorem sizes_apart : sizes.Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := by
  decide +kernel

private theorem sizes_fit : ∀ a ∈ sizes, a.1 + a.2 ≤ btcdRV64BinarySerializer.toNat := by
  decide +kernel

/-- An address lies in a pinned range. -/
private def within (x : Word) (t : Word × Array (BitVec 8)) : Bool :=
  decide (t.1.toNat ≤ x.toNat ∧ x.toNat < t.1.toNat + t.2.size)

/-- The byte that the binary pins at an address. The value of the pool pointer
depends on the run. -/
def pinned (pool : Word → BitVec 8) (x : Word) : BitVec 8 :=
  match images.find? (within x) with
  | some t => t.2[x.toNat - t.1.toNat]?.getD 0
  | none => pool x

/-- The resources of the double hash with the pinned image. -/
def linked (H : GoHeap) (pool : Word → BitVec 8) (e fee : Nat) : Service where
  depth := e + 624
  fee := H.charge 120 + fee + (H.charge 8 + H.charge 4) + fee + 1
  image x := (images.any (within x)) = true ∨ (x - btcdRV64BinarySerializer).toNat < 8
  bytes := pinned pool

private theorem find_eq {x : Word} {t : Word × Array (BitVec 8)} :
    ∀ {l : List (Word × Array (BitVec 8))}, (l.map fun t => (t.1.toNat, t.2.size)).Pairwise
      (fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1) → t ∈ l → within x t = true →
      l.find? (within x) = some t
  | [], _, mem, _ => absurd mem List.not_mem_nil
  | u :: l, pairs, mem, at_ => by
    rw [List.map_cons, List.pairwise_cons] at pairs
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [List.find?_cons, at_]
    have other := pairs.1 _ (List.mem_map_of_mem rest)
    have miss : within x u = false := by
      refine decide_eq_false fun here => ?_
      have here' := of_decide_eq_true at_
      omega
    rw [List.find?_cons, miss]
    exact find_eq pairs.2 rest at_

private theorem parts {t : Word × Array (BitVec 8)} (mem : t ∈ codeParts ++ constantParts) :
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
  have place {i : Nat} (hi : i < t.2.size) :
      (t.1 + BitVec.ofNat 64 i).toNat = t.1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have inside {i : Nat} (hi : i < t.2.size) : within (t.1 + BitVec.ofNat 64 i) t = true := by
    refine decide_eq_true ?_
    rw [place hi]
    omega
  refine ⟨⟨by omega, fun i hi => .inl (List.any_eq_true.mpr ⟨t, mem, inside hi⟩)⟩, fun i hi => ?_⟩
  change pinned pool _ = _
  rw [pinned, find_eq sizes_apart mem (inside hi)]
  dsimp only
  rw [place hi, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hi, Option.getD_some,
    getElem!_pos t.2 i hi]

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
