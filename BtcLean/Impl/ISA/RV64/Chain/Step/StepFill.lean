import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Overload
import BtcLean.Impl.ISA.RV64.Chain.Step.StepReserve

/-!
  # The list of blocks to connect in Core's chain activation on RV64

  Checked claims:
  * `leads_stepFill`: the program fills the vector with the next entries of the branch. The highest
    entry comes first.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide GetAncestor

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell e t x y b : Word}
  {a c g j k n cap bound : Nat} {r u : Nat → Word} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The entries from the height `j` to the height `g`. The highest entry comes first. -/
def Branch.span (bs : Branch) (j g : Nat) : List Word := ((bs.path.take (g + 1)).drop j).reverse

/-- The number of entries. -/
theorem span_length (high : g < bs.length) : (bs.span j g).length = g + 1 - j := by
  rw [Branch.span, List.length_reverse, List.length_drop, List.length_take, path_length]
  omega

/-- One more entry. -/
theorem span_step (at_ : bs.path[j]? = some e) (le : j ≤ g) :
    bs.span j g = bs.span (j + 1) g ++ [e] := by
  have one : (bs.path.take (g + 1))[j]? = some e := by
    rwa [List.getElem?_take, ite_eq_left (by omega)]
  obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp one
  rw [Branch.span, List.drop_eq_getElem_cons lt, is, List.reverse_cons, Branch.span]

/-- The program has the entries that it connects next. -/
def ListFilled (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (S : StepPoint)
    (post : State → Prop) : Prop :=
  ∀ q out, Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap
    (bs.span n (goal n bs.length)) S q out →
      readLE out (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length) →
        q 8 = b + BitVec.ofNat 64 (8 * (goal n bs.length + 1 - n)) → q 20 = b →
          Leads p lib ⟨coreRV64ActivateStepBase + 524#64, q, out⟩ post

set_option maxRecDepth 65536 in
/-- One round of the loop that fills the vector. The next entry has the height `j`. -/
private theorem fill_round (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (some : 0 < n) (less : n < bs.length)
    (fit : goal n bs.length - (n - 1) ≤ cap) (low : n ≤ j + 1) (high : j ≤ goal n bs.length)
    (at_ : bs.path[j]? = Option.some e)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap
      (bs.span (j + 1) (goal n bs.length)) S u heap)
    (aim : readLE heap (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length))
    (u8 : u 8 = b + BitVec.ofNat 64 (8 * (goal n bs.length - j))) (u18 : u 18 = e) (u20 : u 20 = b)
    (u26 : u 26 = BitVec.ofNat 64 (n - 1))
    (next : ListFilled p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap S post)
    (again : ∀ i d q out, j = i + 1 → n ≤ j → bs.path[i]? = Option.some d →
      Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap
        (bs.span (i + 1) (goal n bs.length)) S q out →
          readLE out (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length) →
            q 8 = b + BitVec.ofNat 64 (8 * (goal n bs.length - i)) → q 18 = d → q 20 = b →
              q 26 = BitVec.ofNat 64 (n - 1) →
                Leads p lib ⟨coreRV64ActivateStepBase + 434#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 434#64, u, heap⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have edge := state.vector.edge
  have top : goal n bs.length < bs.length := by unfold goal; omega
  obtain ⟨given, height, small⟩ := path_entry (path.branch.frozen state.here.run.later) at_
  have shown := given.shown
  have form := (height_form small).1
  have size := span_length (j := j + 1) top
  rv_run code' 524
  rw [form]
  refine leads_branch (fun same => ?_) fun more => ?_
  · have same := congrArg BitVec.toNat same
    rw [toNat_small (by omega), toNat_small (by omega)] at same
    obtain rfl : n = j + 1 := by omega
    refine next _ heap { state with regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } aim ?_ (by rv_fact)
    rw [Nat.add_sub_add_right]
    rv_fact
  have above : n ≤ j := by
    refine Nat.le_of_not_lt fun under => more ?_
    rw [show j = n - 1 by omega]
  have room : goal n bs.length - j < cap := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := j) (by omega)
  obtain ⟨d, before⟩ := path_get (bs := bs) (i := i) (by omega)
  have limit := state.vector.small
  unfold largeLimit at limit
  have place := state.vector.cell (i := goal n bs.length - (i + 1)) room
  rv_run code' 418
  rw [ite_eq_right (offsets_ne (by omega) (by omega))]
  have object := state.object
  have count := span_step at_ high
  obtain ⟨l, spot⟩ : ∃ l, goal n bs.length - (i + 1) = l := ⟨_, rfl⟩
  rw [show goal n bs.length + 1 - (i + 1 + 1) = l by omega] at size
  rw [spot] at u8 place
  rv_run code' 422
  refine leads_pause (known := fun out => Changes [(b + BitVec.ofNat 64 (8 * l), 8)] heap out ∧
    readLE out (b + BitVec.ofNat 64 (8 * l)) 8 = e) ⟨by region, by rv_fact; simp⟩
      fun mid ⟨first, value⟩ => ?_
  have same := changes_frozen first (List.forall_mem_singleton.mpr place.write)
  have later := state.here.run.later.frozen same
  have code' := (entry.act.frozen later) .activateStep
  have back := path_back (path.branch.frozen later) before at_
  have host := state.here.saved.1.frozen same
  have keep := host.keep
  have ⟨given', _, _⟩ := path_entry (path.branch.frozen later) before
  have shown' := given'.shown
  have live : d ≠ 0#64 := host.live (by region)
  rv_run code' 434
  rw [ite_eq_right live]
  have off : Apart (r 2 - 320#64, 8) (b + BitVec.ofNat 64 (8 * l), 8) :=
    (object.mono (by region)).mono_right (part_slice (by omega))
  refine leads_pause (known := fun out => Changes [(r 2 - 320#64, 8)] mid out ∧
    readLE out (r 2 - 320#64) 8 = b + (BitVec.ofNat 64 (8 * l) + 8#64)) ⟨by region, by rv_fact⟩
      fun out ⟨second, last⟩ => ?_
  have still : Copy mid out (b + BitVec.ofNat 64 (8 * l)) (b + BitVec.ofNat 64 (8 * l)) 8 :=
    changes_copy second (List.forall_mem_singleton.mpr off)
  have wide : BitVec.ofNat 64 (8 * l) + 8#64 = BitVec.ofNat 64 (8 * (l + 1)) := by
    rw [show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    rfl
  refine again i d _ out rfl above before ?_ ?_ ?_ (by rv_fact) (by rv_fact) (by rv_fact)
  · rw [count]
    refine state.push stack (by omega) ?_ ?_ ?_ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ <;> rw [size]
    · exact (first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans (second.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))
    · exact (read_copied still).trans value
    · rw [← wide]
      exact last
  · have one : Copy heap mid (r 2 - 416#64) (r 2 - 416#64) 8 := changes_copy first
      (List.forall_mem_singleton.mpr ((object.symm.mono (part_slice (by omega))).mono_right
        (by region)))
    have two : Copy mid out (r 2 - 416#64) (r 2 - 416#64) 8 := changes_copy second
      (List.forall_mem_singleton.mpr (by region))
    exact (read_copied (copy_trans two one)).trans aim
  · rw [show goal n bs.length - i = l + 1 by omega, ← wide]
    rv_fact

/-- The loop that fills the vector. The next entry has the height `j`. -/
private theorem fill_loop (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (some : 0 < n) (less : n < bs.length)
    (fit : goal n bs.length - (n - 1) ≤ cap) (low : n ≤ j + 1) (high : j ≤ goal n bs.length)
    (at_ : bs.path[j]? = Option.some e)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap
      (bs.span (j + 1) (goal n bs.length)) S u heap)
    (aim : readLE heap (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length))
    (u8 : u 8 = b + BitVec.ofNat 64 (8 * (goal n bs.length - j))) (u18 : u 18 = e) (u20 : u 20 = b)
    (u26 : u 26 = BitVec.ofNat 64 (n - 1))
    (next : ListFilled p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap S post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 434#64, u, heap⟩ post := by
  induction j generalizing e u heap with
  | zero =>
    exact fill_round entry path some less fit low high at_ state aim u8 u18 u20 u26 next
      fun _ _ _ _ no => absurd no (Nat.succ_ne_zero _).symm
  | succ j loop =>
    refine fill_round entry path some less fit low high at_ state aim u8 u18 u20 u26 next
      fun i d q out same above before state aim q8 q18 q20 q26 => ?_
    obtain rfl := Nat.succ.inj same
    exact loop above (Nat.le_of_succ_le high) before state aim q8 q18 q20 q26

set_option maxRecDepth 65536 in
/-- The program fills the vector with the entries from the height `n` to the height
`goal n bs.length`. -/
theorem leads_stepFill (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (some : 0 < n) (less : n < bs.length)
    (fit : goal n bs.length - (n - 1) ≤ cap)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u heap)
    (aim : readLE heap (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length))
    (u26 : u 26 = BitVec.ofNat 64 (n - 1))
    (next : ListFilled p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap S post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 400#64, u, heap⟩ post := by
  have ⟨host, code, _⟩ := state.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have stack := entry.stack
  have keep := host.keep
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have top : goal n bs.length < bs.length := by unfold goal; omega
  have branch := path.branch.frozen state.here.run.later
  obtain ⟨e, at_⟩ := path_get top
  obtain ⟨given, _, small⟩ := path_entry branch at_
  have shown := given.shown
  have live : e ≠ 0#64 := host.live (by region)
  have tip : (bs.below (goal n bs.length)).tip = e := by
    rw [path_at top] at at_
    exact Option.some.inj at_
  have start : Later p heap heap := .refl
  rv_run code'
  rv_call (leads_ancestorOf (es := bs) (h := goal n bs.length) (cell := cell)
    (code := code.header) (codes := code.index) (chain := branch)
      (some := List.ne_nil_of_length_pos (by omega)) (tip := path.tip) (small := small))
        with q out changes q10
  rw [ite_eq_left top, tip] at q10
  have low : Part (r 2 - 464#64, 32) (stepStack r) := by region
  have step : Changes [(r 2 - 464#64, 32)] heap out := by region
  have used := used_part (state.here.run.node.owned _ (.head _)) low
  have regs : StepRegs K A r t q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_keeps⟩
  have first := state.vector.first
  have last : readLE heap (r 2 - 320#64) 8 = b := by
    have := state.vector.last
    rw [List.length_nil, Nat.mul_zero, BitVec.add_zero] at this
    rv_fact
  replace state := state.called (.changes step (List.forall_mem_singleton.mpr used)) start
    (List.forall_mem_singleton.mpr low) regs
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  rw [Nat.add_zero, Nat.add_zero] at state
  have aim' : readLE out (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length) := by rv_fact
  rv_run code' 434
  rw [ite_eq_right live]
  have none : bs.span (goal n bs.length + 1) (goal n bs.length) = [] :=
    List.length_eq_zero_iff.mp (by rw [span_length top, Nat.sub_self])
  refine fill_loop (S := S) entry path some less fit (by unfold goal; omega) (Nat.le_refl _) at_
    { state with vector := none ▸ state.vector, regs := ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } aim' ?_ (by rv_fact)
        (by rv_fact) (by rv_fact) next
  rw [Nat.sub_self]
  rv_fact

end BtcLean.Impl.ISA.RV64.Chain
