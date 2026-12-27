import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Nonce
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Start

/-!
  # The witness item in CheckWitnessMalleation of Core on x86-64

  The first input of the first transaction must have a witness stack of one item with 32 bytes.

  Checked claims:
  * `nonce`: the code decides this and otherwise goes to the rejection.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word some_rows witnessStacks)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Item)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs d : Word} {c k : Nat} {post : State → Prop} {tx : Tx} {g : Flags}

/-- A size is a number. -/
theorem size_is {n k : Nat} (small : n < 2 ^ 64) (few : k < 2 ^ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k := by
  constructor
  · intro same
    have := congrArg BitVec.toNat same
    rwa [toNat_small small, toNat_small few] at this
  · rintro rfl
    rfl

set_option maxRecDepth 65536 in
/-- The tests of the witness stack. -/
theorem nonce (stage : Stage p H fs c r m u heap) (found : Found p tx k d u heap)
    (some : tx.body.inputs.val ≠ [])
    (bad : ∀ u g heap, Stage p H fs c r m u heap →
      (∀ v : Bytes 32, tx.inputWitness 0 ≠ [v.val]) →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 501#64, u, g, heap, fs⟩ post)
    (next : ∀ u g heap e v, Stage p H fs c r m u heap →
      u 12 = indexWord k → u 13 = e → Item (user p) tx e v heap →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 611#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 458#64, u, g, heap, fs⟩ post := by
  have code' := stage.saved.code .checkWitnessMalleation
  have ⟨u9, u12, object⟩ := found
  obtain ⟨⟨shown, fixed⟩, ⟨_, start, first, last, room, rows⟩, witnesses, _, _, _, _, _, _⟩ :=
    object
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have now (w : Nat → Word) (keeps : Keeps [3, 4, 5, 12, 48] w u) :
      Stage p H fs c r m w heap ∧ w 12 = indexWord k :=
    ⟨{ stage with regs := stage.regs.keep keeps (by decide) }, (keeps 12 (by simp)).trans u12⟩
  rw [first] at witnesses
  obtain ⟨x, xs, ins⟩ := List.exists_cons_of_ne_nil some
  have witness : witnessStacks tx = tx.inputWitness 0 :: (List.range xs.length).map
      fun i => tx.inputWitness (i + 1) := by
    rw [witnessStacks, ins, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [witness] at witnesses
  rw [ins] at last room rows
  have ⟨shown', fixed'⟩ := rows.1.record
  change Shown (reads p) 8 _ at shown'
  change Fixed (writes p) _ at fixed'
  obtain ⟨⟨shown2, fixed2⟩, s, first', last', room', items⟩ := witnesses.1
  change Shown (reads p) 8 _ at shown2
  change Fixed (writes p) _ at fixed2
  simp only [BitVec.add_assoc, addLiterals] at last'
  x_run code' 501 611
  refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
  x_run code' 501 611
  have room2 : 24 * (tx.inputWitness 0).length < 2 ^ 64 := by omega
  have count := size_is (k := 24) room2 (by decide)
  rw [add_sub_cancel_word]
  refine leads_branch (fun one => ?_) fun no => ?_
  swap
  · refine bad _ _ _ (now _ (by clear * -; x_keeps)).1 fun v only => no (count.mpr ?_)
    rw [only]
    rfl
  obtain ⟨y, only⟩ : ∃ y, tx.inputWitness 0 = [y] := by
    have := count.mp one
    exact List.length_eq_one_iff.mp (by omega)
  rw [only] at items
  have item := items.1
  obtain ⟨⟨shown3, fixed3⟩, f, first3, last3, text⟩ := item
  change Shown (reads p) 8 _ at shown3
  change Fixed (writes p) _ at fixed3
  x_run code' 501 611
  have size := size_is (n := y.length) (k := 32) (by have := text.room; omega) (by decide)
  rw [add_sub_cancel_word]
  refine leads_branch (fun full => ?_) fun no => ?_
  swap
  · refine bad _ _ _ (now _ (by clear * -; x_keeps)).1 fun v single => no (size.mpr ?_)
    rw [only, List.cons.injEq] at single
    rw [single.1, v.length_val]
  refine next _ _ _ start ⟨y, size.mp full⟩ (now _ ?keeps).1 (now _ ?keeps).2 rfl
    ⟨only, shown2, fixed2, s, first', items.1⟩
  clear * -
  x_keeps

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
