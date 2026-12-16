import BtcLean.Impl.ISA.RV64.EngineWitnessSegment

/-!
  # Caller images over a supplied transaction on both btcd targets

  The constructor's selected fields and all the linked images have
  priority over the fallback. This lets an extended transaction
  supply the other fields without moving earlier segments.

  Checked claims:
  * The old zero-filled layout is recovered with zero fallback.
  * The installed segments retain all their original bytes.
  * A range disjoint from every listed segment reads the fallback.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Segment

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word RecordsMapped)

/-- Overlay the listed segments on caller-provided memory. -/
def loadWith (fallback : Memory) (parts : List Segment) : Memory :=
  fun x => if parts.any (fun seg => decide ((x - seg.start).toNat < seg.size)) then
    load parts x else fallback x

variable {parts : List Segment} {i lower : Nat} {seg : Segment} {fallback : Memory}

/-- A zero fallback gives the original memory at every address. -/
theorem loadWith_zero (parts : List Segment) :
    loadWith (fun _ => 0) parts = load parts := by
  funext x
  unfold loadWith
  split
  · rfl
  rename_i absent
  induction parts with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, not_or] at absent
    simp only [load]
    split
    · split
      · have miss := absent.1
        rw [BitVec.toNat_sub] at miss
        omega
      · rfl
    · exact ih absent.2

/-- Every listed byte is read from the original image. -/
theorem overlay (mem : seg ∈ parts) (j : Nat) (hj : j < seg.size) :
    loadWith fallback parts (seg.start + word j) = load parts (seg.start + word j) := by
  unfold loadWith
  apply ite_eq_left
  refine List.any_eq_true.mpr ⟨seg, mem, decide_eq_true ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  exact (Nat.mod_le ..).trans_lt hj

/-- An unoccupied byte retains its fallback value. -/
theorem outsideWith {x : Word} (away : ∀ part ∈ parts, part.size ≤ (x - part.start).toNat) :
    loadWith fallback parts x = fallback x := by
  unfold loadWith
  apply ite_eq_right
  intro covered
  obtain ⟨part, mem, hit⟩ := List.any_eq_true.mp covered
  exact (away part mem).not_gt (of_decide_eq_true hit)

/-- Disjoint reads see the supplied initial memory. -/
theorem outsideReadWith {x : Word} {n : Nat}
    (away : ∀ part ∈ parts, DisjointRead part.start part.size x n) :
    readLE (loadWith fallback parts) x n = readLE fallback x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun part mem j hj => away part mem j (by omega)),
      outsideWith (fun part mem => away part mem n (by omega))]

/-- Every listed segment retains its bytes over arbitrary memory. -/
theorem installedWith (ok : ordered lower parts) (mem : seg ∈ parts)
    (j : Nat) (hj : j < seg.size) : loadWith fallback parts (seg.start + word j) = seg.byte j :=
  (overlay mem j hj).trans (installed ok mem j hj)

/-- Each listed image is still mapped byte for byte. -/
theorem mappedWith {base : Word} {code : Array (BitVec 8)} (ok : ordered lower parts)
    (idx : parts[i]? = some (image base code)) : Text.Mapped base code (loadWith fallback parts) :=
  installedWith ok (listed idx)

/-- A complete listed word takes precedence over the fallback. -/
theorem readFieldWith {base value : Word} (ok : ordered lower parts)
    (idx : parts[i]? = some (field base value)) :
    readLE (loadWith fallback parts) base 8 = value := by
  refine Eq.trans ?_ (readField ok idx)
  suffices ∀ n, n ≤ 8 → readLE (loadWith fallback parts) base n = readLE (load parts) base n from
    this 8 le_rfl
  intro n bound
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (by omega)]
    have eq : loadWith fallback parts (base + word n) = load parts (base + word n) :=
      overlay (listed idx) n bound
    rw [eq]

/-- Every byte of every opcode record still agrees with the pinned table. -/
theorem recordsWith {base : Word} {data : Array (BitVec 256)} (ok : ordered lower parts)
    (idx : parts[i]? = some (table base data)) :
    RecordsMapped base data (loadWith fallback parts) := by
  intro n hn j hj
  refine Eq.trans ?_ (records ok idx n hn j hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit : n * 32 + j < data.size * 32 := by omega
  exact overlay (listed idx) (n * 32 + j) fit

end BtcLean.Impl.ISA.RV64.EngineWitness.Segment
