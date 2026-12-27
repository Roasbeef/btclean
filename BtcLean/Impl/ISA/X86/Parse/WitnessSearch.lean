import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.X86.Parse.WitnessLoop

/-!
  # The search for a witness on x86-64

  With all witness stacks read, the reader looks for a stack with an item. A
  transaction in the witness form with only empty stacks is refused.

  Checked claims:
  * `witnessSearch`: the search ends at the test of the flags if a stack has an
    item, and at the refusal if none has.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (shown_slice offsets_ne)
open BtcLean.Impl.ISA.RV64.Parse (word_add shown_row)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b d : Word}
  {size n k c j : Nat} {bs rest : List UInt8} {ins : List TxIn} {wits : List WitnessStack}
  {m start heap : Memory} {r u : Nat → Word} {g : Flags}

/-- The header of a witness stack has two equal addresses if the stack is empty. -/
theorem WitnessAt.header (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs n wits 0
      rest heap) (lt : j < ins.length) (lt' : j < wits.length) :
    Shown (user p).readable 8 (d + BitVec.ofNat 64 (104 * j) + 80#64, 24) ∧
      (readLE heap (d + BitVec.ofNat 64 (104 * j) + 80#64) 8 =
        readLE heap (d + BitVec.ofNat 64 (104 * j) + 88#64) 8 ↔ wits[j].val = []) := by
  have row : Shown (user p).readable 8 (d + BitVec.ofNat 64 (104 * j), 104) :=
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
def WitnessFound (fs : Word) (r : Nat → Word) (ins : List TxIn) (wits : List WitnessStack)
    (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧ Forward t.regs ∧
    ((∃ x ∈ List.zipWith SegwitInput.mk ins wits, x.witness.NonEmpty) ∧
      t.pc = coreAMD64ReadTxBase + 2363#64 ∨
    (¬∃ x ∈ List.zipWith SegwitInput.mk ins wits, x.witness.NonEmpty) ∧
      t.pc = coreAMD64ReadTxBase + 2461#64)

set_option maxRecDepth 65536 in
/-- The rest of the search. The first `j` witness stacks are empty. -/
theorem witnessNext (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs n wits 0 rest
      heap) (lt : j < ins.length) (before : ∀ i (lt : i < wits.length), i < j → wits[i].val = [])
    (u0 : u 0 = d + BitVec.ofNat 64 (104 * j) + 80#64) (u1 : u 1 = BitVec.ofNat 64 j)
    (u2 : u 2 = BitVec.ofNat 64 ins.length) (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2354#64, u, g, heap, fs⟩
      (WitnessFound fs r ins wits heap) := by
  have total := s.progress.count
  obtain ⟨gap, dist⟩ : ∃ gap, ins.length = j + 1 + gap := ⟨ins.length - j - 1, by omega⟩
  induction gap generalizing j u g with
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
    rw [← spot] at same shown u0
    have one : Span (reads p) (e + 80#64) 8 := by
      have := (shown_slice (o := 0) (k := 8) shown (by decide)).read
      change Span (reads p) (e + 80#64 + 0#64) 8 at this
      rwa [BitVec.add_zero] at this
    have two : Span (reads p) (e + 88#64) 8 := by
      have := (shown_slice (o := 8) (k := 8) shown (by decide)).read
      rwa [BitVec.add_assoc] at this
    x_run code'
    refine leads_branch (fun eq => ?_) fun ne => ?_
    swap
    · exact .done ⟨rfl, rfl, by x_fact, by x_fact, .inl
        ⟨full fun none => ne (same.mpr none).symm, rfl⟩⟩
    have before' (i : Nat) (lt' : i < wits.length) (le : i < j + 1) : wits[i].val = [] := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with less | rfl
      · exact before i lt' less
      · exact same.mp eq.symm
    x_run code'
  · refine leads_branch (fun _ => ?_) fun no => absurd (by rw [dist, word_add]) no
    refine .done ⟨rfl, rfl, by x_fact, by x_fact, .inr ⟨?_, rfl⟩⟩
    rintro ⟨x, mem, full⟩
    obtain ⟨i, lt', rfl⟩ := List.getElem_of_mem mem
    rw [List.length_zipWith] at lt'
    rw [List.getElem_zipWith] at full
    exact full (before' i (by omega) (by omega))
  · refine leads_branch (fun eq => ?_) fun _ => ?_
    · have := congrArg BitVec.toNat eq
      rw [word_add, toNat_small (by omega), toNat_small (by omega)] at this
      omega
    refine ih (j := j + 1) (by omega) before' ?_ (by rw [← word_add]; x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by omega)
    rw [Nat.mul_succ, ← word_add (n := 104 * j) (k := 104), ← BitVec.add_assoc, ← spot,
      BitVec.add_assoc]
    x_fact

set_option maxRecDepth 65536 in
/-- The search for a witness stack with an item. -/
theorem witnessSearch (s : WitnessAt p lib H fs kind v l r m start a b d size c ins bs n wits 0
      rest heap) (some : ins ≠ []) (u0 : u 0 = d) (u2 : u 2 = BitVec.ofNat 64 ins.length)
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2333#64, u, g, heap, fs⟩
      (WitnessFound fs r ins wits heap) := by
  have pos : 0 < ins.length := List.length_pos_iff.mpr some
  have code' := s.env.code .readTx
  x_run code' 2354
  refine witnessNext (j := 0) s pos (fun i _ no => absurd no (Nat.not_lt_zero _)) ?_ ?_ ?_ ?_ ?_
  · simp only [Nat.mul_zero, BitVec.add_zero]
    x_fact
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Parse
