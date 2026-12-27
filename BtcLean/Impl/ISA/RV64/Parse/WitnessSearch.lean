import BtcLean.Impl.ISA.RV64.Parse.WitnessLoop

/-!
  # The search for witness data in Core on RV64

  A transaction in the form with witnesses must have at least one witness stack
  that is not empty.

  Checked claims:
  * `witnessSearch`: the code finds out whether a witness stack has an item.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d : Word}
  {size n k c j : Nat} {bs rest : List UInt8} {ins : List TxIn} {wits : List WitnessStack}
  {m start heap : Memory} {r u : Nat → Word}

/-- The header of a witness stack has two equal addresses if the stack is empty. -/
theorem WitnessAt.header (s : WitnessAt p lib H cell kind v r m start a b d size c ins bs n wits 0
      rest heap) (lt : j < ins.length) (lt' : j < wits.length) :
    Shown p.readable 8 (d + BitVec.ofNat 64 (104 * j) + 80#64, 24) ∧
      (readLE heap (d + BitVec.ofNat 64 (104 * j) + 80#64) 8 =
        readLE heap (d + BitVec.ofNat 64 (104 * j) + 88#64) 8 ↔ wits[j].val = []) := by
  have row : Shown p.readable 8 (d + BitVec.ofNat 64 (104 * j), 104) :=
    shown_row (step := 104) s.block.owned.toShown lt (by decide)
  have made := s.done j (by rw [List.length_zipWith]; omega)
  rw [List.getElem_zipWith] at made
  obtain ⟨_, _, _, header, b, first, last, room, _⟩ := made.now row
  change readLE heap (d + BitVec.ofNat 64 (104 * j) + 80#64) 8 = b at first
  change readLE heap (d + BitVec.ofNat 64 (104 * j) + 80#64 + 8#64) 8 =
    b + BitVec.ofNat 64 (24 * wits[j].val.length) at last
  change b.toNat + 24 * wits[j].val.length < 2 ^ 63 at room
  rw [BitVec.add_assoc] at last
  change readLE heap (d + BitVec.ofNat 64 (104 * j) + 88#64) 8 = _ at last
  refine ⟨header.shown, ?_⟩
  rw [first, last]
  constructor
  · intro same
    by_contra full
    have pos : 0 < wits[j].val.length := List.length_pos_iff.mpr full
    exact offsets_ne (b := b) (o := 0) (q := 24 * wits[j].val.length) (by omega) (by omega)
      (by rwa [BitVec.add_zero])
  · intro none
    rw [none]
    simp

/-- The search is over. Either a witness stack has an item, or none has. -/
def WitnessFound (r : Nat → Word) (ins : List TxIn) (wits : List WitnessStack) (heap : Memory)
    (t : State) : Prop :=
  t.mem = heap ∧ t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧ Keeps [3, 4] t.regs r ∧
    ((∃ x ∈ List.zipWith SegwitInput.mk ins wits, x.witness.NonEmpty) ∧
      t.pc = coreRV64ReadTxBase + 1608#64 ∨
    (¬∃ x ∈ List.zipWith SegwitInput.mk ins wits, x.witness.NonEmpty) ∧
      t.pc = coreRV64ReadTxBase + 1696#64)

set_option maxRecDepth 65536 in
/-- The rest of the search. The first `j` witness stacks are empty. -/
theorem witnessNext (s : WitnessAt p lib H cell kind v r m start a b d size c ins bs n wits 0 rest
      heap) (lt : j < ins.length) (before : ∀ i (lt : i < wits.length), i < j → wits[i].val = [])
    (u2 : u 2 = r 2 - 368#64) (u22 : u 22 = r 10) (u13 : u 13 = BitVec.ofNat 64 j)
    (u14 : u 14 = BitVec.ofNat 64 ins.length)
    (u15 : u 15 = d + BitVec.ofNat 64 (104 * j) + 80#64) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 1600#64, u, heap⟩ (WitnessFound r ins wits heap) := by
  have total := s.progress.count
  obtain ⟨gap, dist⟩ : ∃ gap, ins.length = j + 1 + gap := ⟨ins.length - j - 1, by omega⟩
  induction gap generalizing j u with
  | zero => ?_
  | succ gap ih => ?_
  all_goals
    have ⟨shown, same⟩ := s.header lt (by omega)
    have low := s.block.low
    have code' := s.env.code .readTx
    have full (nonzero : wits[j].val ≠ []) :
        ∃ x ∈ List.zipWith SegwitInput.mk ins wits, x.witness.NonEmpty := by
      refine ⟨⟨ins[j], wits[j]⟩, ?_, nonzero⟩
      rw [← List.getElem_zipWith (f := SegwitInput.mk) (h := by
        rw [List.length_zipWith]
        omega)]
      exact List.getElem_mem _
    obtain ⟨e, spot⟩ : ∃ e, e = d + BitVec.ofNat 64 (104 * j) := ⟨_, rfl⟩
    rw [← spot] at same shown u15
    rv_run code' 1608 1600
    refine leads_branch (fun eq => ?_) fun ne => ?_
    swap
    · exact .done ⟨rfl, by rv_fact, by rv_fact, by dsimp only; rv_keeps, .inl
        ⟨full fun none => ne (same.mpr none), rfl⟩⟩
    have before' (i : Nat) (lt' : i < wits.length) (le : i < j + 1) : wits[i].val = [] := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with less | rfl
      · exact before i lt' less
      · exact same.mp eq
    rv_run code' 1600
  · rw [ite_eq_left (by rw [dist, word_add])]
    refine .done ⟨rfl, by rv_fact, by rv_fact, by dsimp only; rv_keeps, .inr ⟨?_, rfl⟩⟩
    rintro ⟨x, mem, full⟩
    obtain ⟨i, lt', rfl⟩ := List.getElem_of_mem mem
    rw [List.length_zipWith] at lt'
    rw [List.getElem_zipWith] at full
    exact full (before' i (by omega) (by omega))
  · rw [word_add, ite_eq_right fun eq => ?_]
    · refine ih (j := j + 1) (by omega) before' (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) ?_ (by rv_keeps) (by omega)
      rw [Nat.mul_succ, ← word_add (n := 104 * j) (k := 104), ← BitVec.add_assoc, ← spot,
        BitVec.add_assoc]
      rv_fact
    · have := congrArg BitVec.toNat eq
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega

set_option maxRecDepth 65536 in
/-- The search for a witness stack with an item. -/
theorem witnessSearch (s : WitnessAt p lib H cell kind v r m start a b d size c ins bs n wits 0
      rest heap) (some : ins ≠ []) (u2 : u 2 = r 2 - 368#64) (u22 : u 22 = r 10)
    (u14 : u 14 = BitVec.ofNat 64 ins.length) (u15 : u 15 = d) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 1580#64, u, heap⟩ (WitnessFound r ins wits heap) := by
  have pos : 0 < ins.length := List.length_pos_iff.mpr some
  have low := s.block.low
  have code' := s.env.code .readTx
  rv_run code' 1600
  refine leads_branch (fun none => absurd (ofNat_zero (by omega) none) (by omega)) fun _ => ?_
  rv_run code' 1600
  exact witnessNext (j := 0) s pos (fun i _ no => absurd no (Nat.not_lt_zero _)) (by rv_fact)
    (by rv_fact) (by rv_fact) (by rv_fact) (by simp only [Nat.mul_zero, BitVec.add_zero]; rv_fact)
    (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Parse
