import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveRecords

/-!
  # Core's `ActivateBestChain` on RV64 reports the connected blocks

  After a step, the program walks over the list of connected blocks. It checks that each record
  has an entry and a block, and it tells the queue of events about the block. Without a queue it
  only does the checks.

  Checked claims:
  * `leads_reportRecords`: the walk ends with the same node and the same references.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict b : Word} {n i : Nat} {s : σ} {u : Nat → Word}
  {cs : List Word} {m : Memory} {goal : State → Prop} {rest : List TipBlock}

/-- The callee saved registers that the reports do not change. -/
def reportKept : List Nat := [3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- The program reports the records from the record `i` to the end of the list. S0 points to the
current record and S3 to the end. -/
theorem leads_reportRecords (host : Host p lib cell m) (act : Linked p CoreActiveRV64.image m)
    (calls : DriveCalls p lib H P M verdict) (ready : DriveReady p H M s u m)
    (held : M.holds s cs m) (some_ : rest ≠ [])
    (count : i + rest.length = n)
    (whole : ∀ x ∈ rest, x.entry ≠ 0#64 ∧ x.block ≠ 0#64)
    (records : ∀ j x, rest[j]? = some x →
      readLE m (b + BitVec.ofNat 64 (24 * (i + j))) 8 = x.entry ∧
        readLE m (b + BitVec.ofNat 64 (24 * (i + j)) + 8#64) 8 = x.block)
    (shown : Shown p.readable 8 (b, 24 * n)) (used : H.Owned m b (24 * n))
    (clear : Outer (M.parts s) (b, 24 * n))
    (apart : Apart (u 2 - 2097152#64, 2097152) (b, 24 * n)) (this_ : u 18 = P.state)
    (here : u 8 = b + BitVec.ofNat 64 (24 * i)) (edge : u 19 = b + BitVec.ofNat 64 (24 * n))
    (next : ∀ q heap, q 2 = u 2 → Keeps reportKept q u → M.holds s cs heap →
      DriveStayed p H (M.parts s) (u 2) m heap →
      Leads p lib ⟨coreRV64ActivateBestBase + 634#64, q, heap⟩ goal) :
    Leads p lib ⟨coreRV64ActivateBestBase + 586#64, u, m⟩ goal := by
  induction rest generalizing i u m with
  | nil => exact absurd rfl some_
  | cons x xs ih =>
    obtain ⟨atEntry, atBlock⟩ := records 0 x rfl
    rw [Nat.add_zero] at atEntry atBlock
    obtain ⟨entry, block⟩ := whole x (.head _)
    have inside : i < n := by simp only [List.length_cons] at count; omega
    have code' := act .activateBest
    have reads := calls.reads held
    obtain ⟨⟨ownerShown, _⟩, owner⟩ := reads.owner
    obtain ⟨⟨hearsShown, _⟩, hears⟩ := reads.hears
    have slot0 : Shown p.readable 8 (b + BitVec.ofNat 64 (24 * i), 8) :=
      word_of_words shown (o := 24 * i) (by omega) (by omega)
    have slot8 : Shown p.readable 8 (b + BitVec.ofNat 64 (24 * i) + 8#64, 8) := by
      have := word_of_words shown (o := 24 * i + 8) (by omega) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rv_run code'
    refine leads_branch (fun yes => absurd yes block) fun _ => ?_
    rv_run code'
    refine leads_branch (fun yes => absurd yes entry) fun _ => ?_
    rv_run code'
    have outer : Outer ((u 2 - 2097152#64, 2097152) :: M.parts s) (b, 24 * n) :=
      List.forall_mem_cons.mpr ⟨apart, clear⟩
    have start : PLift (Linked p CoreActiveRV64.image m) := ⟨act⟩
    suffices tail : ∀ q heap, q 2 = u 2 → Keeps reportKept q u →
        q 8 = b + BitVec.ofNat 64 (24 * i) → M.holds s cs heap →
        DriveStayed p H (M.parts s) (u 2) m heap →
        Leads p lib ⟨coreRV64ActivateBestBase + 628#64, q, heap⟩ goal by
      refine leads_branch (fun quiet => ?_) fun loud => ?_
      · exact tail _ _ (by simp [Btcd.RiscV.put_apply]) (by rv_keeps)
          (by simp [Btcd.RiscV.put_apply, here]) held .refl
      · rv_run code'
        refine drive_quiet (sp := u 2) host.keep (calls.roles
          (ready.next (by simp [Btcd.RiscV.put_apply])) held (by simp [Btcd.RiscV.put_apply]))
          (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply])
          fun q1 m1 t1 top1 saves1 grows1 stayed1 out => ?_
        obtain ⟨rfl, held1⟩ := out
        simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
        have keeps1 : Keeps reportKept q1 u := fun k mem => by
          have old : k ∈ saved := by
            simp only [reportKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
            omega
          have other : k ≠ 1 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 15 := by
            simp only [reportKept, List.mem_cons, List.not_mem_nil, or_false] at mem
            omega
          rw [saves1 k old]
          simp [Btcd.RiscV.put_apply, other]
        have here1 : q1 8 = b + BitVec.ofNat 64 (24 * i) := by
          rw [saves1 8 (by decide)]; simp [Btcd.RiscV.put_apply, here]
        have queue1 : q1 9 = P.signals := by
          rw [saves1 9 (by decide)]; simp [Btcd.RiscV.put_apply]
        have copy1 := stayed1.copy _ _ used outer
        have again : readLE m1 (b + BitVec.ofNat 64 (24 * i)) 8 = x.entry :=
          (read_copied (copy_slice (o := 24 * i) (k := 8) copy1 (by omega))).trans atEntry
        have code1 := (start.down.frozen stayed1.frozen) .activateBest
        rv_run code1
        refine drive_quiet (sp := u 2) host.keep (calls.tells
          (ready.after stayed1 grows1 (by simp [Btcd.RiscV.put_apply, top1])) held1
          (by simp [Btcd.RiscV.put_apply])) (by simp [Btcd.RiscV.put_apply])
          (by simp [Btcd.RiscV.put_apply, top1]) fun q2 m2 t2 top2 saves2 grows2 stayed2 out => ?_
        obtain ⟨rfl, held2⟩ := out
        simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
        have same2 : Keeps saved q2 q1 := fun k mem => by
          have other : k ≠ 1 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by
            simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
            omega
          rw [saves2 k mem]
          simp [Btcd.RiscV.put_apply, other]
        refine tail q2 m2 top2 (fun k mem => ?_) ((same2 8 (by decide)).trans here1) held2
          (stayed1.trans Grows.refl stayed2)
        have old : k ∈ saved := by
          simp only [reportKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
          omega
        exact (same2 k old).trans (keeps1 k mem)
    intro q heap top keeps here1 held1 stayed
    have code1 := (start.down.frozen stayed.frozen) .activateBest
    have edge1 : q 19 = b + BitVec.ofNat 64 (24 * n) := (keeps 19 (by decide)).trans edge
    rv_run code1 634
    have step : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [show 24 * (i + 1) = 24 * i + 24 from by omega, BitVec.ofNat_add]
    have after : Keeps reportKept
        (Btcd.RiscV.put q 8 (b + (BitVec.ofNat 64 (24 * i) + 24#64))) u := by rv_keeps
    have top2 : (Btcd.RiscV.put q 8 (b + (BitVec.ofNat 64 (24 * i) + 24#64))) 2 = u 2 := by
      simpa [Btcd.RiscV.put_apply] using top
    refine leads_branch (fun same => ?_) fun more => ?_
    · exact next _ _ top2 after held1 stayed
    · have some' : xs ≠ [] := by
        rintro rfl
        apply more
        rw [step, show 24 * (i + 1) = 24 * n from by simp at count; omega]
      have copy := stayed.copy _ _ used outer
      refine ih (i := i + 1) (host.frozen stayed.frozen) (start.down.frozen stayed.frozen)
        (ready.after stayed Grows.refl top2) held1 some' (by
          simp only [List.length_cons] at count; omega)
        (fun y mem => whole y (.tail _ mem)) (fun j y at' => ?_) (stayed.owned _ _ used clear)
        (by rw [top2]; exact apart) (by rw [after 18 (by decide)]; exact this_)
        (by simp [Btcd.RiscV.put_apply, step]) (by rw [after 19 (by decide)]; exact edge)
        fun q' heap' top' keeps' held' stayed' => ?_
      · have old := records (j + 1) y (by simpa using at')
        rw [show i + (j + 1) = i + 1 + j from by omega] at old
        have fit : 24 * (i + 1 + j) + 24 ≤ 24 * n := by
          have := (List.getElem?_eq_some_iff.mp at').1
          simp only [List.length_cons] at count
          omega
        have second := copy_slice (o := 24 * (i + 1 + j) + 8) (k := 8) copy (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at second
        exact ⟨(read_copied (copy_slice (o := 24 * (i + 1 + j)) (k := 8) copy (by omega))).trans
          old.1, (read_copied second).trans old.2⟩
      · exact next q' heap' (top'.trans top2) (fun k mem => (keeps' k mem).trans (after k mem))
          held' (stayed.trans Grows.refl (by rwa [top2] at stayed'))

end BtcLean.Impl.ISA.RV64.Chain
