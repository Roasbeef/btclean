import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveDrop
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # Core's `ActivateBestChain` on RV64 releases the list of connected blocks

  After a round of the loop, the list of connected blocks goes away. The program walks over its
  records of 24 bytes and gives the reference of each record back.

  Checked claims:
  * `leads_dropRecords`: after the walk, the program holds no reference to a block of the list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict b : Word} {n i : Nat} {s : σ} {u : Nat → Word}
  {m : Memory} {goal : State → Prop} {rest : List TipBlock}

/-- A word of a range of words. -/
theorem word_of_words {read : Word → Prop} {a : Word} {n o : Nat} (h : Shown read 8 (a, n))
    (fit : o + 8 ≤ n) (even : o % 8 = 0) : Shown read 8 (a + BitVec.ofNat 64 o, 8) := by
  refine ⟨?_, (shown_slice h fit).read⟩
  have := h.aligned
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
  omega

/-- The walk ends behind the last record. -/
private theorem last_record {x : TipBlock} {xs : List TipBlock}
    (count : i + (x :: xs).length = n) (small : 24 * n < 2 ^ 32)
    (same : b + BitVec.ofNat 64 (24 * n) = b + (BitVec.ofNat 64 (24 * i) + 24#64)) : xs = [] := by
  refine List.length_eq_zero_iff.mp ?_
  rw [List.length_cons] at count
  have wide : 24 * n < 2 ^ 64 := small.trans (by decide)
  have fits : 24 * i + 24 < 2 ^ 64 := Nat.lt_of_le_of_lt
    (by rw [← count]; clear small wide same; omega) wide
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp same)
  rw [show (24#64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide, Nat.mod_eq_of_lt fits] at eq
  clear small wide fits same
  omega

/-- The callee saved registers that the walk over the records does not change. -/
def recordKept : List Nat := [3, 4, 9, 18, 19, 21, 22, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- The program walks over the records from the record `i` to the end of the list and releases
them. S4 points to the current record and S3 to the end. -/
theorem leads_dropRecords (host : Host p lib cell m) (act : Linked p CoreActiveRV64.image m)
    (calls : DriveCalls p lib H P M verdict) (ready : DriveReady p H M s u m)
    (held : M.holds s (rest.map (·.control)) m) (some_ : rest ≠ [])
    (count : i + rest.length = n) (small : 24 * n < 2 ^ 32)
    (controls : ∀ x ∈ rest, x.control ≠ 0#64)
    (records : ∀ j x, rest[j]? = some x →
      readLE m (b + BitVec.ofNat 64 (24 * (i + j)) + 16#64) 8 = x.control)
    (shown : Shown p.readable 8 (b, 24 * n)) (used : H.Owned m b (24 * n))
    (clear : Outer (M.parts s) (b, 24 * n))
    (apart : Apart (u 2 - 2097152#64, 2097152) (b, 24 * n))
    (here : u 20 = b + BitVec.ofNat 64 (24 * i)) (edge : u 19 = b + BitVec.ofNat 64 (24 * n))
    (threads : u 21 ≠ 0#64) (one : u 23 = 1#64)
    (next : ∀ q heap, q 2 = u 2 → Keeps recordKept q u → M.holds s [] heap →
      DriveStayed p H (M.parts s) (u 2) m heap →
      Leads p lib ⟨coreRV64ActivateBestBase + 670#64, q, heap⟩ goal) :
    Leads p lib ⟨coreRV64ActivateBestBase + 642#64, u, m⟩ goal := by
  induction rest generalizing i u m with
  | nil => exact absurd rfl some_
  | cons x xs ih =>
    have at_ := records 0 x rfl
    rw [Nat.add_zero] at at_
    have nonzero := controls x (.head _)
    have inside : i < n := by simp only [List.length_cons] at count; omega
    have code' := act .activateBest
    have slot : Shown p.readable 8 (b + BitVec.ofNat 64 (24 * i) + 16#64, 8) := by
      have := word_of_words shown (o := 24 * i + 16) (by omega) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rv_run code'
    refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
    rv_run code'
    refine leads_branch (fun yes => absurd yes threads) fun _ => ?_
    refine leads_dropRecord (c := x.control) (cs := xs.map TipBlock.control) (s := s) (cell := cell)
      host act calls (ready.next (q := Btcd.RiscV.put u 8 x.control)
        (by simp [Btcd.RiscV.put_apply]))
      (show M.holds s (x.control :: xs.map TipBlock.control) m from held)
        (by simp [Btcd.RiscV.put_apply]) (by simpa [Btcd.RiscV.put_apply] using threads)
      (by simpa [Btcd.RiscV.put_apply] using one) fun q heap top saves alive stayed => ?_
    have top1 : q 2 = u 2 := top.trans (by simp [Btcd.RiscV.put_apply])
    have keeps : Keeps recordKept q u := fun n mem => by
      have other : n ≠ 8 := by rintro rfl; exact absurd mem (by decide)
      have old : n ∈ saved := by
        simp only [recordKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
      rw [saves n old]
      simp [Btcd.RiscV.put_apply, other]
    have stayed1 : DriveStayed p H (M.parts s) (u 2) m heap := by
      simpa [Btcd.RiscV.put_apply] using stayed
    have here1 : q 20 = b + BitVec.ofNat 64 (24 * i) := by
      rw [saves 20 (by decide)]; simpa [Btcd.RiscV.put_apply] using here
    have code1 := (act.frozen stayed1.frozen) .activateBest
    rv_run code1 670
    have step : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [show 24 * (i + 1) = 24 * i + 24 from by omega, BitVec.ofNat_add]
    have after : Keeps recordKept (Btcd.RiscV.put q 20 (b + (BitVec.ofNat 64 (24 * i) + 24#64))) u
      :=
      fun n mem => by
        have other : n ≠ 20 := by rintro rfl; exact absurd mem (by decide)
        simp [Btcd.RiscV.put_apply, other, keeps n mem]
    have length : xs.length + 1 = (x :: xs).length := rfl
    refine leads_branch (fun same => ?_) fun more => ?_
    · have none : xs = [] := last_record count small same
      subst none
      exact next _ _ (by simpa [Btcd.RiscV.put_apply] using top1) after alive stayed1
    · have some' : xs ≠ [] := by
        rintro rfl
        apply more
        rw [step, show 24 * (i + 1) = 24 * n from by simp at count; omega]
      have stayedOwned := stayed1.owned _ _ used clear
      have outer : Outer ((u 2 - 2097152#64, 2097152) :: M.parts s) (b, 24 * n) :=
        List.forall_mem_cons.mpr ⟨apart, clear⟩
      have copy := stayed1.copy _ _ used outer
      have top2 : (Btcd.RiscV.put q 20 (b + (BitVec.ofNat 64 (24 * i) + 24#64))) 2 = u 2 := by
        simpa [Btcd.RiscV.put_apply] using top1
      refine ih (i := i + 1) (u := Btcd.RiscV.put q 20 (b + (BitVec.ofNat 64 (24 * i) + 24#64)))
        (m := heap) (host.frozen stayed1.frozen) (act.frozen stayed1.frozen)
        (ready.after stayed1 Grows.refl top2) alive some' (by
          simp only [List.length_cons] at count; omega)
        (fun y mem => controls y (.tail _ mem)) (fun j y at' => ?_) stayedOwned
        (by rw [top2]; exact apart) (by simp [Btcd.RiscV.put_apply, step])
        (by rw [after 19 (by decide)]; exact edge) (by rw [after 21 (by decide)]; exact threads)
        (by rw [after 23 (by decide)]; exact one) fun q' heap' top' keeps' held' stayed' => ?_
      · have old := records (j + 1) y (by simpa using at')
        rw [show i + (j + 1) = i + 1 + j from by omega] at old
        rw [← old]
        have fit : 24 * (i + 1 + j) + 16 + 8 ≤ 24 * n := by
          have := (List.getElem?_eq_some_iff.mp at').1
          simp only [List.length_cons] at count
          omega
        have slice := copy_slice (o := 24 * (i + 1 + j) + 16) (k := 8) copy fit
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at slice
        exact read_copied slice
      · refine next q' heap' (top'.trans top2) (fun n mem => (keeps' n mem).trans (after n mem))
          held' (stayed1.trans Grows.refl (by rwa [top2] at stayed'))

end BtcLean.Impl.ISA.RV64.Chain
