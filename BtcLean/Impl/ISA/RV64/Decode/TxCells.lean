import BtcLean.Impl.ISA.RV64.Decode.CellsApart
import BtcLean.Impl.ISA.RV64.Decode.TxRead

/-!
  # The slices of a transaction

  Checked claims:

  * `mem_txCells`: the slices belong to the input scripts, the witness items and the output
    scripts.
  * `txCells_bytes`: the number of all bytes.
  * `txCells_apart`: the slices do not meet.
  * `txCells_far`: a range that does not meet any slice of the three kinds.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Go

/-- The slices of the input scripts, the witness items and the output scripts. -/
def txCells (A B : Word) (D : Nat → Word) (ins : List TxIn) (wits : List WitnessStack)
    (outs : List TxOut) : List (Word × List UInt8) :=
  inputCells A (fun i => (ins.map fun x => x.scriptSig.code.val).getD i []) D
    (fun i => (wits.map fun w => w.val.length).getD i 0)
    (fun i j => ((wits.map fun w => w.val.map fun y => y.val).getD i []).getD j []) 0 ins.length ++
  outputCells B (fun i => (outs.map fun x => x.scriptPubKey.code.val).getD i []) 0 outs.length

variable {A P B O : Word} {D : Nat → Word} {ins : List TxIn} {wits : List WitnessStack}
  {outs : List TxOut} {b : Word × List UInt8} {W : List (Word × Nat)} {q : Word × Nat}

/-- The members are the slices of the input scripts, the witness items and the output
scripts. -/
theorem mem_txCells (same : wits.length = ins.length) : b ∈ txCells A B D ins wits outs ↔
    (∃ t, ∃ lt : t < ins.length,
      b = (A + BitVec.ofNat 64 (96 * t) + 40#64, ins[t].scriptSig.code.val)) ∨
    (∃ t, ∃ lt : t < wits.length, ∃ u, ∃ lt' : u < wits[t].val.length,
      b = (D t + BitVec.ofNat 64 (24 * u), wits[t].val[u].val)) ∨
    ∃ t, ∃ lt : t < outs.length,
      b = (B + BitVec.ofNat 64 (32 * t) + 8#64, outs[t].scriptPubKey.code.val) := by
  rw [txCells, List.mem_append, mem_inputCells, mem_outputCells]
  constructor
  · rintro (⟨t, -, lt, rfl | mem⟩ | ⟨t, -, lt, rfl⟩)
    · exact .inl ⟨t, by omega, by simp [show t < ins.length by omega]⟩
    · obtain ⟨u, -, lt', rfl⟩ := mem_itemCells.mp mem
      have lt₁ : t < wits.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt₁,
        Option.map_some, Option.getD_some, Nat.zero_add] at lt'
      exact .inr (.inl ⟨t, lt₁, u, lt', by simp [lt₁, lt']⟩)
    · exact .inr (.inr ⟨t, by omega, by simp [show t < outs.length by omega]⟩)
  · rintro (⟨t, lt, rfl⟩ | ⟨t, lt, u, lt', rfl⟩ | ⟨t, lt, rfl⟩)
    · exact .inl ⟨t, by omega, by omega, .inl (by simp [lt])⟩
    · exact .inl ⟨t, by omega, by omega, .inr (mem_itemCells.mpr
        ⟨u, by omega, by simp [lt, lt'], by simp [lt, lt']⟩)⟩
    · exact .inr ⟨t, by omega, by omega, by simp [lt]⟩

/-- The number of bytes of witness items. -/
private theorem itemCells_bytes {d : Word} {x : Nat → List UInt8} {j m : Nat} :
    cellBytes (itemCells d x j m) = ((List.range' j m).map fun t => (x t).length).sum := by
  induction m generalizing j with
  | zero => rfl
  | succ m next =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ← next]
    simp [itemCells, cellBytes]

/-- The number of bytes of outputs. -/
private theorem outputCells_bytes {x : Nat → List UInt8} {j m : Nat} :
    cellBytes (outputCells B x j m) = ((List.range' j m).map fun t => (x t).length).sum := by
  induction m generalizing j with
  | zero => rfl
  | succ m next =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ← next]
    simp [outputCells, cellBytes]

/-- The number of bytes of inputs. -/
private theorem inputCells_bytes {x : Nat → List UInt8} {c : Nat → Nat}
    {y : Nat → Nat → List UInt8} {j m : Nat} :
    cellBytes (inputCells A x D c y j m) = ((List.range' j m).map fun t => (x t).length).sum +
      ((List.range' j m).map fun t =>
        ((List.range' 0 (c t)).map fun u => (y t u).length).sum).sum := by
  induction m generalizing j with
  | zero => rfl
  | succ m next =>
    simp only [List.range'_succ, List.map_cons, List.sum_cons]
    rw [← itemCells_bytes (d := D j) (x := y j)]
    simp only [inputCells, cellBytes, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append] at next ⊢
    rw [next]
    omega

/-- A sum over the indexes of a list. -/
private theorem range_sum {α : Type} {l : List α} {g : Nat → Nat} {h : α → Nat}
    (same : ∀ t, ∀ lt : t < l.length, g t = h l[t]) :
    ((List.range' 0 l.length).map g).sum = (l.map h).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro t one two
    simp only [List.length_map, List.length_range'] at one
    simpa using same t one

/-- The number of all bytes. -/
theorem txCells_bytes (same : wits.length = ins.length) :
    cellBytes (txCells A B D ins wits outs) =
      (ins.map fun x => x.scriptSig.code.val.length).sum +
      (wits.map fun y => (y.val.map fun z => z.val.length).sum).sum +
      (outs.map fun x => x.scriptPubKey.code.val.length).sum := by
  have split {a b : List (Word × List UInt8)} : cellBytes (a ++ b) = cellBytes a + cellBytes b := by
    simp [cellBytes]
  rw [txCells, split, inputCells_bytes, outputCells_bytes]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · exact range_sum fun t lt => by simp [lt]
  · rw [← same]
    refine range_sum fun t lt => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
      Option.map_some, Option.getD_some]
    exact range_sum fun u lt' => by simp [lt']
  · exact range_sum fun t lt => by simp [lt]

/-- The arrays of the transaction do not meet. -/
structure ArraysApart (A P B O : Word) (D : Nat → Word) (wits : List WitnessStack) (i o : Nat) :
    Prop where
  /-- The outputs and their addresses. -/
  bo : Apart (B, 32 * o) (O, 8 * o)
  /-- The outputs and the inputs. -/
  ba : Apart (B, 32 * o) (A, 96 * i)
  /-- The outputs and the addresses of the inputs. -/
  bp : Apart (B, 32 * o) (P, 8 * i)
  /-- The addresses of the outputs and the inputs. -/
  oa : Apart (O, 8 * o) (A, 96 * i)
  /-- The addresses of the inputs and the inputs. -/
  ap : Apart (A, 96 * i) (P, 8 * i)
  /-- The items and the other arrays. -/
  items : ∀ t, ∀ lt : t < wits.length, ∀ q ∈ arrayRanges A P B O i o,
    Apart (D t, 24 * wits[t].val.length) q
  /-- The items of two witnesses. -/
  pair : ∀ t u, ∀ lt : t < u, ∀ lt' : u < wits.length,
    Apart (D t, 24 * wits[t].val.length) (D u, 24 * wits[u].val.length)

/-- The ranges of the transaction do not meet. -/
theorem ArraysApart.of {i o : Nat}
    (pairs : (stackRanges D wits ++ (arrayRanges A P B O i o ++ W)).Pairwise Apart) :
    ArraysApart A P B O D wits i o := by
  obtain ⟨first, rest, cross⟩ := List.pairwise_append.mp pairs
  obtain ⟨arrays, -, -⟩ := List.pairwise_append.mp rest
  simp only [arrayRanges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at arrays
  obtain ⟨⟨bo, ba, bp⟩, ⟨oa, -⟩, ap, -⟩ := arrays
  refine ⟨bo, ba, bp, oa, ap, fun t lt q mem => ?_, fun t u lt lt' => ?_⟩
  · exact cross _ (List.mem_mapIdx.mpr ⟨t, lt, rfl⟩) q (List.mem_append_left _ mem)
  · have := List.pairwise_iff_getElem.mp first t u (by simp [stackRanges]; omega)
      (by simpa [stackRanges] using lt') lt
    simpa [stackRanges] using this

/-- The slices do not meet. -/
theorem txCells_apart (apart : ArraysApart A P B O D wits ins.length outs.length)
    (same : wits.length = ins.length) (few : ins.length < 2 ^ 32) (few' : outs.length < 2 ^ 32)
    (small : ∀ w ∈ wits, w.val.length < 2 ^ 32) : CellsApart (txCells A B D ins wits outs) := by
  have size {t : Nat} (lt : t < ins.length) :
      (wits.map fun w => w.val.length).getD t 0 = (wits[t]'(by omega)).val.length := by
    simp [show t < wits.length by omega]
  refine List.pairwise_append.mpr ⟨inputCells_apart (N := ins.length) (by omega) (by omega)
    (fun t lt => ?_) (fun t lt => ?_) (fun t u lt lt' => ?_), outputCells_apart
      (N := outs.length) (by omega) (by omega), fun a mem b mem' => ?_⟩
  · rw [size lt]
    have := small _ (List.getElem_mem (show t < wits.length by omega))
    omega
  · rw [size lt]
    exact apart.items t (by omega) _ (by simp [arrayRanges])
  · rw [size lt', size (by omega)]
    exact apart.pair t u lt (by omega)
  · obtain ⟨u, -, high, rfl⟩ := mem_outputCells.mp mem'
    dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨t, -, lt, rfl | mem⟩ := mem_inputCells.mp mem
    · dsimp only
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (apart_parts apart.ba (by omega) (by omega)).symm
    · obtain ⟨v, -, high', rfl⟩ := mem_itemCells.mp mem
      dsimp only
      rw [size (by omega)] at high'
      exact apart_parts (apart.items t (by omega) (B, 32 * outs.length) (by simp [arrayRanges]))
        (by omega) (by omega)

/-- A range that does not meet the slices of the three kinds does not meet any slice. -/
theorem txCells_far (same : wits.length = ins.length)
    (one : ∀ t < ins.length, Apart q (A + BitVec.ofNat 64 (96 * t + 40), 24))
    (two : ∀ t, ∀ lt : t < wits.length, Apart q (D t, 24 * wits[t].val.length))
    (three : ∀ t < outs.length, Apart q (B + BitVec.ofNat 64 (32 * t + 8), 24)) :
    ∀ c ∈ txCells A B D ins wits outs, Apart q (c.1, 24) := by
  intro c mem
  rcases (mem_txCells same).mp mem with ⟨t, lt, rfl⟩ | ⟨t, lt, u, lt', rfl⟩ | ⟨t, lt, rfl⟩
  · dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact one t lt
  · exact apart_part (two t lt) (by omega)
  · dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact three t lt

end BtcLean.Impl.ISA.RV64.Decode
