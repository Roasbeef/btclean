import BtcLean.Impl.ISA.RV64.Chain.Step.StepFill
import BtcLean.Impl.ISA.X86.Chain.EntryAncestor
import BtcLean.Impl.ISA.X86.Chain.Step.StepReserve

/-!
  # The list of blocks to connect in Core's chain activation on x86-64

  Checked claims:
  * `leads_stepFill`: the program fills the vector with the next entries of the branch. The highest
    entry comes first.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs e t x y b : Word}
  {a c j k n cap bound : Nat} {r u : Nat → Word} {g : Flags} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The program has the entries that it connects next. -/
def ListFilled (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (S : StepPoint)
    (post : State → Prop) : Prop :=
  ∀ q g out, Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap
    (bs.span n (goal n bs.length)) S q out →
      readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length) →
        q 3 = b + BitVec.ofNat 64 (8 * (goal n bs.length + 1 - n)) →
          readLE out (r 4 - 392#64) 8 = b →
            Leads p lib ⟨coreAMD64ActivateStepBase + 872#64, q, g, out, fs⟩ post

set_option maxRecDepth 65536 in
/-- One round of the loop that fills the vector. The next entry has the height `j`. -/
private theorem fill_round (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (some : 0 < n) (less : n < bs.length)
    (fit : goal n bs.length - (n - 1) ≤ cap) (low : n ≤ j + 1) (high : j ≤ goal n bs.length)
    (at_ : bs.path[j]? = Option.some e)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap
      (bs.span (j + 1) (goal n bs.length)) S u heap)
    (aim : readLE heap (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length))
    (begin : readLE heap (r 4 - 392#64) 8 = b)
    (u3 : u 3 = b + BitVec.ofNat 64 (8 * (goal n bs.length - j))) (u12 : u 12 = e)
    (u14 : u 14 = BitVec.ofNat 64 (n - 1))
    (next : ListFilled p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap S post)
    (again : ∀ i d q g out, j = i + 1 → n ≤ j → bs.path[i]? = Option.some d →
      Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap
        (bs.span (i + 1) (goal n bs.length)) S q out →
          readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length) →
            readLE out (r 4 - 392#64) 8 = b →
              q 3 = b + BitVec.ofNat 64 (8 * (goal n bs.length - i)) → q 12 = d →
                q 14 = BitVec.ofNat 64 (n - 1) →
                  Leads p lib ⟨coreAMD64ActivateStepBase + 698#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 698#64, u, g, heap, fs⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have edge := state.vector.edge
  have top : goal n bs.length < bs.length := by unfold goal; omega
  obtain ⟨given, height, small⟩ := path_entry (path.branch.frozen state.here.run.later) at_
  have shown : Shown (reads p) 8 (e, 28) := given.shown
  have size := span_length (j := j + 1) top
  x_run code' 872
  refine leads_branch (fun same => ?_) fun more => ?_
  · have same := (height_same small (by omega)).mp same
    obtain rfl : n = j + 1 := by omega
    refine next _ _ heap { state with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } aim ?_
      begin
    rw [Nat.add_sub_add_right]
    x_fact
  have above : n ≤ j := by
    refine Nat.le_of_not_lt fun under => more ?_
    rw [show j = n - 1 by omega]
  have room : goal n bs.length - j < cap := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := j) (by omega)
  obtain ⟨d, before⟩ := path_get (bs := bs) (i := i) (by omega)
  have limit := state.vector.small
  unfold largeLimit at limit
  have place : Owned (reads p) (writes p) 8 _ := state.vector.cell
    (i := goal n bs.length - (i + 1)) room
  x_run code' 672 722
  rw [ite_eq_right (offsets_ne (by omega) (by omega))]
  have object := state.object
  have count := span_step at_ high
  obtain ⟨l, spot⟩ : ∃ l, goal n bs.length - (i + 1) = l := ⟨_, rfl⟩
  rw [show goal n bs.length + 1 - (i + 1 + 1) = l by omega] at size
  rw [spot] at u3 place
  x_run code' 675
  refine leads_pause (known := fun out => Changes [(b + BitVec.ofNat 64 (8 * l), 8)] heap out ∧
    readLE out (b + BitVec.ofNat 64 (8 * l)) 8 = e) ⟨by region, by x_fact; simp⟩
      fun mid ⟨first, value⟩ => ?_
  have same : Frozen (user p) heap mid := changes_frozen (p := user p) first
    (List.forall_mem_singleton.mpr place.write)
  have later := state.here.run.later.frozen same
  have code' := (entry.act.frozen later) .activateStep
  have back := path_back (path.branch.frozen later) before at_
  obtain ⟨given', _, _⟩ := path_entry (path.branch.frozen later) before
  have shown' : Shown (reads p) 8 (d, 28) := given'.shown
  have live : d ≠ 0#64 := entry.host.live (by region)
  x_run code' 698
  rw [ite_eq_right live]
  have off : Apart (r 4 - 272#64, 8) (b + BitVec.ofNat 64 (8 * l), 8) :=
    (object.mono (by region)).mono_right (part_slice (by omega))
  refine leads_pause (known := fun out => Changes [(r 4 - 272#64, 8)] mid out ∧
    readLE out (r 4 - 272#64) 8 = b + (BitVec.ofNat 64 (8 * l) + 8#64)) ⟨by region, by x_fact⟩
      fun out ⟨second, last⟩ => ?_
  have still : Copy mid out (b + BitVec.ofNat 64 (8 * l)) (b + BitVec.ofNat 64 (8 * l)) 8 :=
    changes_copy second (List.forall_mem_singleton.mpr off)
  have wide : BitVec.ofNat 64 (8 * l) + 8#64 = BitVec.ofNat 64 (8 * (l + 1)) := by
    rw [show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    rfl
  have stay {q : Word × Nat} (part : Part q (slotPart r)) (gap : Apart (r 4 - 272#64, 8) q) :
      Copy heap out q.1 q.1 q.2 := copy_trans (changes_copy second
    (List.forall_mem_singleton.mpr gap)) (changes_copy first (List.forall_mem_singleton.mpr
      ((object.symm.mono (part_slice (by omega))).mono_right part)))
  refine again i d _ _ out rfl above before ?_ ?_ ?_ ?_ (by x_fact) (by x_fact)
  · rw [count]
    refine state.push stack (by omega) ?_ ?_ ?_ ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ <;>
      rw [size]
    · exact (first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans (second.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))
    · exact (read_copied still).trans value
    · rw [← wide]
      exact last
  · exact (read_copied (stay (q := (r 4 - 320#64, 4)) (by region) (by region))).trans aim
  · exact (read_copied (stay (q := (r 4 - 392#64, 8)) (by region) (by region))).trans begin
  · rw [show goal n bs.length - i = l + 1 by omega, ← wide]
    x_fact

/-- The loop that fills the vector. The next entry has the height `j`. -/
private theorem fill_loop (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (some : 0 < n) (less : n < bs.length)
    (fit : goal n bs.length - (n - 1) ≤ cap) (low : n ≤ j + 1) (high : j ≤ goal n bs.length)
    (at_ : bs.path[j]? = Option.some e)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap
      (bs.span (j + 1) (goal n bs.length)) S u heap)
    (aim : readLE heap (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length))
    (begin : readLE heap (r 4 - 392#64) 8 = b)
    (u3 : u 3 = b + BitVec.ofNat 64 (8 * (goal n bs.length - j))) (u12 : u 12 = e)
    (u14 : u 14 = BitVec.ofNat 64 (n - 1))
    (next : ListFilled p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap S post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 698#64, u, g, heap, fs⟩ post := by
  induction j generalizing e u g heap with
  | zero =>
    exact fill_round entry path some less fit low high at_ state aim begin u3 u12 u14 next
      fun _ _ _ _ _ no => absurd no (Nat.succ_ne_zero _).symm
  | succ j loop =>
    refine fill_round entry path some less fit low high at_ state aim begin u3 u12 u14 next
      fun i d q g out same above before state aim begin q3 q12 q14 => ?_
    obtain rfl := Nat.succ.inj same
    exact loop above (Nat.le_of_succ_le high) before state aim begin q3 q12 q14

set_option maxRecDepth 65536 in
/-- The program fills the vector with the entries from the height `n` to the height
`goal n bs.length`. -/
theorem leads_stepFill (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (some : 0 < n) (less : n < bs.length)
    (fit : goal n bs.length - (n - 1) ≤ cap)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S u heap)
    (aim : readLE heap (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length))
    (u14 : u 14 = BitVec.ofNat 64 (n - 1))
    (next : ListFilled p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap S post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 625#64, u, g, heap, fs⟩ post := by
  have ⟨host, code, _⟩ := state.here.saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨_, ⟨s1, _⟩, _⟩ := state.vars
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have top : goal n bs.length < bs.length := by unfold goal; omega
  have branch := path.branch.frozen state.here.run.later
  obtain ⟨e, at_⟩ := path_get top
  obtain ⟨given, _, small⟩ := path_entry branch at_
  have shown : Shown (reads p) 8 (e, 28) := given.shown
  have live : e ≠ 0#64 := host.live (by region)
  have tip : (bs.below (goal n bs.length)).tip = e := by
    rw [path_at top] at at_
    exact Option.some.inj at_
  have word : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (goal n bs.length)))) = BitVec.ofNat 32 (goal n bs.length) := by
    rw [height_word small, BitVec.setWidth_ofNat_of_le (by decide)]
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4308239#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
  have aim : readLE e0 (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length) := by x_fact
  replace state := state.vary (q := u) stack (push.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, .refl⟩)) state.regs
  clear push s1 code' given shown
  have code := state.here.saved.2.1
  have branch := path.branch.frozen state.here.run.later
  have start : Frozen (user p) e0 e0 := fun _ _ => rfl
  x_call (leads_entryAncestor (es := bs) (h := goal n bs.length) (fs := fs) host code.index
    code.header (chain := branch) (some := List.ne_nil_of_length_pos (by omega)) (tip := path.tip)
      (target := word) (low := small)) with q out changes q0
  rw [ite_eq_left top, tip] at q0
  have low : Part (r 4 + 18446744073709551192#64, 24) (stepStack r) := by region
  have used := used_part (state.here.run.node.owned _ (.head _)) low
  have regs : StepRegs K r t q := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
  have last := state.vector.last
  rw [List.length_nil, Nat.mul_zero, BitVec.add_zero] at last
  have first := state.vector.first
  have aim' : readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length) := by x_fact
  have first' : readLE out (r 4 - 280#64) 8 = b := by x_fact
  have last' : readLE out (r 4 - 272#64) 8 = b := by x_fact
  replace state := state.called (.changes changes (List.forall_mem_singleton.mpr used))
    ‹Frozen (user p) e0 out› (List.forall_mem_singleton.mpr low) regs
  rw [Nat.add_zero, Nat.add_zero] at state
  clear changes first last aim branch used start
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have q14 : q 14 = BitVec.ofNat 64 (n - 1) := by x_fact
  have ⟨q4, q5, q15, df⟩ := regs
  x_run code' 698
  rw [ite_eq_right live]
  have none : bs.span (goal n bs.length + 1) (goal n bs.length) = [] :=
    List.length_eq_zero_iff.mp (by rw [span_length top, Nat.sub_self])
  refine leads_pause (known := fun fin => Changes [(r 4 - 392#64, 8)] out fin ∧
    readLE fin (r 4 - 392#64) 8 = b ∧ readLE fin (r 4 - 320#64) 4 =
      BitVec.ofNat 64 (goal n bs.length)) ⟨by region, by x_fact, by x_fact⟩
        fun fin ⟨step, begin, aim⟩ => ?_
  refine fill_loop (S := S) entry path some less fit (by unfold goal; omega) (Nat.le_refl _) at_
    (none ▸ state.vary stack (step.parts (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩))
      ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩) aim begin ?_ (by x_fact) (by x_fact) next
  rw [Nat.sub_self]
  x_fact

end BtcLean.Impl.ISA.X86.Chain
