import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Start

/-!
  # The witness item in CheckWitnessMalleation of Core on RV64

  The first input of the first transaction must have a witness stack of one item with 32 bytes.

  Checked claims:
  * `nonce`: the code decides this and otherwise goes to the rejection.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell d : Word} {c k : Nat} {post : State → Prop} {tx : Tx}

/-- The end of a range minus a number is the start if the number is the size. -/
theorem back_start {s : Word} {n : Nat} (c : Word) (small : n < 2 ^ 64) :
    s + (BitVec.ofNat 64 n + c) = s ↔ n = (-c).toNat := by
  constructor <;> intro same <;> bv_omega

/-- The witness item of the first input at `e`. -/
structure Item (p : Permissions) (tx : Tx) (e : Word) (v : Bytes 32) (heap : Memory) : Prop where
  /-- It is the only item. -/
  only : tx.inputWitness 0 = [v.val]
  /-- The pointer to the stack is readable. -/
  shown : Shown p.readable 8 (e + 80#64, 24)
  /-- It is never written. -/
  fixed : Fixed p.writable (e + 80#64, 24)
  /-- The item. -/
  item : ∃ s, readLE heap (e + 80#64) 8 = s ∧ ItemAt p s v.val heap

/-- The item survives changes of writable bytes. -/
theorem Item.frozen {mid : Memory} {e : Word} {v : Bytes 32} (h : Item p tx e v mid)
    (keep : Frozen p mid heap) : Item p tx e v heap := by
  obtain ⟨only, shown, fixed, s, first, item⟩ := h
  exact ⟨only, shown, fixed, s,
    ((Given.mk shown fixed).first keep 8 (by decide)).trans first, item.frozen keep⟩

set_option maxRecDepth 65536 in
/-- The tests of the witness stack. -/
theorem nonce (stage : Stage p lib H cell c r m u heap) (found : Found p tx k d u heap)
    (some : tx.body.inputs.val ≠ [])
    (bad : ∀ u heap, Stage p lib H cell c r m u heap →
      (∀ v : Bytes 32, tx.inputWitness 0 ≠ [v.val]) →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 410#64, u, heap⟩ post)
    (next : ∀ u heap e v, Stage p lib H cell c r m u heap →
      u 20 = BitVec.ofNat 64 k → u 19 = e → Item p tx e v heap →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 486#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 374#64, u, heap⟩ post := by
  have code' := stage.saved.code .checkWitnessMalleation
  have ⟨u28, u20, object⟩ := found
  obtain ⟨⟨shown, fixed⟩, ⟨_, start, first, last, room, rows⟩, witnesses, _, _, _, _, _, _⟩ :=
    object
  have now (w : Nat → Word) (keeps : Keeps (20 :: 28 :: 2 :: 8 :: 9 :: 18 :: untouched) w u) :
      Stage p lib H cell c r m w heap ∧ Found p tx k d w heap :=
    ⟨{ stage with regs := stage.regs.keep keeps (by decide) },
      (keeps 28 (by simp)).trans u28, (keeps 20 (by simp)).trans u20, found.object⟩
  rw [first] at witnesses
  obtain ⟨x, xs, ins⟩ := List.exists_cons_of_ne_nil some
  have witness : witnessStacks tx = tx.inputWitness 0 :: (List.range xs.length).map
      fun i => tx.inputWitness (i + 1) := by
    rw [witnessStacks, ins, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [witness] at witnesses
  rw [ins] at last room rows
  have ⟨shown', fixed'⟩ := rows.1.record
  obtain ⟨⟨shown2, fixed2⟩, s, first', last', room', items⟩ := witnesses.1
  simp only [BitVec.add_assoc, addLiterals] at last'
  rv_run code' 410 486
  refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
  rv_run code' 410 486
  have count := back_start (s := s) (n := 24 * (tx.inputWitness 0).length)
    18446744073709551592#64 (by omega)
  refine leads_branch (fun one => ?_) fun no => ?_
  swap
  · refine bad _ _ (now _ (by clear * -; rv_keeps)).1 fun v only => no (count.mpr ?_)
    rw [only]
    rfl
  obtain ⟨y, only⟩ : ∃ y, tx.inputWitness 0 = [y] := by
    have := count.mp one
    refine List.length_eq_one_iff.mp ?_
    change _ = 24 at this
    omega
  rw [only] at items
  have item := items.1
  obtain ⟨⟨shown3, fixed3⟩, f, first3, last3, text⟩ := item
  have size := back_start (s := f) (n := y.length) 18446744073709551584#64
    (by have := text.room; omega)
  rv_run code' 410 486
  refine leads_branch (fun full => ?_) fun no => ?_
  swap
  · refine bad _ _ (now _ (by clear * -; rv_keeps)).1 fun v single => no (size.mpr ?_)
    rw [only, List.cons.injEq] at single
    rw [single.1, v.length_val]
    rfl
  refine next _ _ start ⟨y, size.mp full⟩ (now _ ?keeps).1 (now _ ?keeps).2.u20 rfl
    ⟨only, shown2, fixed2, s, first', items.1⟩
  clear * -
  rv_keeps

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
