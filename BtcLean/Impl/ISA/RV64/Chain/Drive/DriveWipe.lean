import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveRecords

/-!
  # Core's `ActivateBestChain` on RV64 releases the list when the inner loop ends

  When the inner loop stops early, the list of connected blocks may still have records. The program
  calls `_M_release` for each record that has a counter of references. An empty record has none.

  Checked claims:
  * `leads_wipeRecords`: after the walk, the program holds no reference to a block of the list.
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

/-- The callee saved registers that this walk does not change. -/
def wipeKept : List Nat := [3, 4, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The counters of the records that have one. -/
def liveControls (xs : List TipBlock) : List Word :=
  (xs.map TipBlock.control).filter (· ≠ 0#64)

set_option maxRecDepth 65536 in
/-- The program walks over the records from the record `i` to the end of the list and gives their
references back. S1 points to the current record and S3 to the end. -/
theorem leads_wipeRecords (host : Host p lib cell m) (act : Linked p CoreActiveRV64.image m)
    (calls : DriveCalls p lib H P M verdict) (ready : DriveReady p H M s u m)
    (held : M.holds s (liveControls rest) m) (some_ : rest ≠ [])
    (count : i + rest.length = n) (small : 24 * n < 2 ^ 32)
    (records : ∀ j x, rest[j]? = some x →
      readLE m (b + BitVec.ofNat 64 (24 * (i + j)) + 16#64) 8 = x.control)
    (shown : Shown p.readable 8 (b, 24 * n)) (used : H.Owned m b (24 * n))
    (clear : Outer (M.parts s) (b, 24 * n))
    (apart : Apart (u 2 - 2097152#64, 2097152) (b, 24 * n))
    (here : u 9 = b + BitVec.ofNat 64 (24 * i)) (edge : u 19 = b + BitVec.ofNat 64 (24 * n))
    (next : ∀ q heap, q 2 = u 2 → Keeps wipeKept q u → M.holds s [] heap →
      DriveStayed p H (M.parts s) (u 2) m heap →
      Leads p lib ⟨coreRV64ActivateBestBase + 1076#64, q, heap⟩ goal) :
    Leads p lib ⟨coreRV64ActivateBestBase + 1058#64, u, m⟩ goal := by
  induction rest generalizing i u m with
  | nil => exact absurd rfl some_
  | cons x xs ih =>
    have at_ := records 0 x rfl
    rw [Nat.add_zero] at at_
    have inside : i < n := by simp only [List.length_cons] at count; omega
    have code' := act .activateBest
    have slot : Shown p.readable 8 (b + BitVec.ofNat 64 (24 * i) + 16#64, 8) := by
      have := word_of_words shown (o := 24 * i + 16) (by omega) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    have start : PLift (Linked p CoreActiveRV64.image m) := ⟨act⟩
    have outer : Outer ((u 2 - 2097152#64, 2097152) :: M.parts s) (b, 24 * n) :=
      List.forall_mem_cons.mpr ⟨apart, clear⟩
    suffices tail : ∀ q heap, q 2 = u 2 → Keeps wipeKept q u →
        q 9 = b + BitVec.ofNat 64 (24 * i) → M.holds s (liveControls xs) heap →
        DriveStayed p H (M.parts s) (u 2) m heap →
        Leads p lib ⟨coreRV64ActivateBestBase + 1070#64, q, heap⟩ goal by
      rv_run code'
      refine leads_branch (fun none => ?_) fun live => ?_
      · refine tail _ _ (by simp [Btcd.RiscV.put_apply]) (by rv_keeps)
          (by simp [Btcd.RiscV.put_apply, here]) ?_ .refl
        simpa [liveControls, none] using held
      · have held' : M.holds s (x.control :: liveControls xs) m := by
          simpa [liveControls, live] using held
        rv_run code'
        refine drive_quiet (sp := u 2) host.keep (calls.releases
          (ready.next (by simp [Btcd.RiscV.put_apply])) held' (by simp [Btcd.RiscV.put_apply]))
          (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply])
          fun q1 m1 t1 top1 saves1 grows1 stayed1 out => ?_
        obtain ⟨rfl, held1⟩ := out
        simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
        have same1 : Keeps saved q1 u := fun k mem => by
          have other : k ≠ 1 ∧ k ≠ 10 := by
            simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
            omega
          rw [saves1 k mem]
          simp [Btcd.RiscV.put_apply, other]
        refine tail q1 m1 top1 (fun k mem => same1 k ?_) ((same1 9 (by decide)).trans here) held1
          stayed1
        simp only [wipeKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
    intro q heap top keeps here1 held1 stayed
    have code1 := (start.down.frozen stayed.frozen) .activateBest
    have edge1 : q 19 = b + BitVec.ofNat 64 (24 * n) := (keeps 19 (by decide)).trans edge
    rv_run code1 1076
    have step : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [show 24 * (i + 1) = 24 * i + 24 from by omega, BitVec.ofNat_add]
    have after : Keeps wipeKept
        (Btcd.RiscV.put q 9 (b + (BitVec.ofNat 64 (24 * i) + 24#64))) u := by rv_keeps
    have top2 : (Btcd.RiscV.put q 9 (b + (BitVec.ofNat 64 (24 * i) + 24#64))) 2 = u 2 := by
      simpa [Btcd.RiscV.put_apply] using top
    refine leads_branch (fun same => ?_) fun more => ?_
    · have none : xs = [] := last_record count small same
      subst none
      exact next _ _ top2 after held1 stayed
    · have some' : xs ≠ [] := by
        rintro rfl
        apply more
        rw [step, show 24 * (i + 1) = 24 * n from by simp at count; omega]
      have copy := stayed.copy _ _ used outer
      refine ih (i := i + 1) (host.frozen stayed.frozen) (start.down.frozen stayed.frozen)
        (ready.after stayed Grows.refl top2) held1 some' (by
          simp only [List.length_cons] at count; omega)
        (fun j y at' => ?_) (stayed.owned _ _ used clear) (by rw [top2]; exact apart)
        (by simp [Btcd.RiscV.put_apply, step]) (by rw [after 19 (by decide)]; exact edge)
        fun q' heap' top' keeps' held' stayed' => ?_
      · have old := records (j + 1) y (by simpa using at')
        rw [show i + (j + 1) = i + 1 + j from by omega] at old
        have fit : 24 * (i + 1 + j) + 24 ≤ 24 * n := by
          have := (List.getElem?_eq_some_iff.mp at').1
          simp only [List.length_cons] at count
          omega
        have slice := copy_slice (o := 24 * (i + 1 + j) + 16) (k := 8) copy (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at slice
        exact (read_copied slice).trans old
      · exact next q' heap' (top'.trans top2) (fun k mem => (keeps' k mem).trans (after k mem))
          held' (stayed.trans Grows.refl (by rwa [top2] at stayed'))

end BtcLean.Impl.ISA.RV64.Chain
