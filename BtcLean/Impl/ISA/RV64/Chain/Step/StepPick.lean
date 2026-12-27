import BtcLean.Impl.ISA.RV64.Chain.Step.StepFill

/-!
  # The next block in Core's chain activation on RV64

  Checked claims:
  * `leads_stepPick`: the program takes the next entry from the end of the vector. If the entry is
    the best candidate, the program copies the pointers of the caller to its block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell e t x y b z : Word}
  {a c g j k l n cap bound total : Nat} {r u : Nat → Word} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- An entry of the list. The highest entry comes first. -/
theorem span_get (low : j ≤ n) (high : n ≤ g) (top : g < bs.length)
    (at_ : bs.path[n]? = some e) : (bs.span j g)[g - n]? = some e := by
  have size := path_length (es := bs)
  rw [Branch.span, List.getElem?_reverse (by
    rw [List.length_drop, List.length_take]
    omega), List.length_drop, List.length_take, List.getElem?_drop, List.getElem?_take,
    show j + (min (g + 1) bs.path.length - j - 1 - (g - n)) = n by omega, ite_eq_left (by omega)]
  exact at_

/-- The registers and the variable of the loop that connects blocks. There are `l` more blocks in
the vector at `b`, the highest one has the height `g`, and the flag for threads is `z`. -/
def RoundRegs (r : Nat → Word) (b z : Word) (g l : Nat) (u : Nat → Word) (heap : Memory) : Prop :=
  u 8 = b + BitVec.ofNat 64 (8 * l) ∧ u 20 = b ∧ u 26 = z ∧ u 27 = 1#64 ∧
    readLE heap (r 2 - 416#64) 8 = BitVec.ofNat 64 g

/-- The two temporary pointers `v` and `w` are null, or they lead to the block of the best
candidate `e`. In this case there is one more reference to the block. -/
def Picked (A : StepPlace) (r : Nat → Word) (e : Word) (k k' : Nat) (v w : Word) (heap : Memory) :
    Prop :=
  readLE heap (r 2 - 344#64) 8 = v ∧ readLE heap (r 2 - 336#64) 8 = w ∧
    (v = 0#64 ∧ w = 0#64 ∧ k' = k ∨
      v = A.block ∧ w = A.control ∧ w ≠ 0#64 ∧ e = A.most ∧ k' = k + 1)

/-- The place of the last entry of the list. -/
private theorem spot_place : b + BitVec.ofNat 64 (8 * (l + 1)) + 18446744073709551608#64 =
    b + BitVec.ofNat 64 (8 * l) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * l) = w
  bv_decide

/-- What the program does behind the choice of the block. -/
private abbrev PickNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e z : Word) (g l : Nat) (post : State → Prop) : Prop :=
  ∀ q out S' k' v w, Climbing p lib H W K A fits cell r m k' V R ts x y t bs a n bound b cap xs S' q
    out → RoundRegs r b z g l q out → q 12 = e → q 19 = w → Picked A r e k k' v w out →
      Leads p lib ⟨coreRV64ActivateStepBase + 552#64, q, out⟩ post

set_option maxRecDepth 65536 in
/-- The program adds a reference to the block of the caller. -/
private theorem pick_hold (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b z g l u heap) (real : A.control ≠ 0#64) (best : e = A.most)
    (one : readLE heap (r 2 - 344#64) 8 = A.block) (two : readLE heap (r 2 - 336#64) 8 = A.control)
    (spill : readLE heap (r 2 - 384#64) 8 = e)
    (u1 : u 1 = coreRV64ActivateStepBase + 1084#64) (u10 : u 10 = A.control + 48#64)
    (u11 : u 11 = 1#64) (u19 : u 19 = A.control)
    (next : PickNext p lib H W K A fits cell r m k V R ts x y t bs a n (bound + c) b cap xs e z g l
      post) : Leads p lib ⟨8744824#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have ready := state.here.bare (c := c) u2 (by rw [u1]; decide) stack (room_less room
    (Nat.le_trans (Nat.add_le_add_right state.cost c) enough))
  obtain ⟨z', stage, le⟩ := state.stage
  rw [stage] at ready
  refine leads_handed (entry.calls.holds ready real entry.few u10 u11) state.here.saved.1.keep
    fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨state', copies⟩ := state.quiet (q' := q) u2 step same ⟨q2.trans u2, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ le
  have slots : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 128 := copies (slotPart r) (by simp)
  have code' := (entry.act.frozen state'.here.run.later) .activateStep
  have keep := state'.here.saved.1.keep
  rw [u1]
  rv_run code' 552
  exact next _ out _ (k + 1) _ _ { state' with regs := ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩ (by rv_fact) (by rv_fact) ⟨by rv_fact, by rv_fact,
        .inr ⟨rfl, rfl, real, best, rfl⟩⟩

set_option maxRecDepth 65536 in
/-- The program picks the entry `e` with the height `n` and copies the pointers to its block. -/
theorem leads_stepPick (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u heap)
    (at_ : xs[l]? = some e) (regs : RoundRegs r b z g (l + 1) u heap)
    (threads : z ≠ 0#64)
    (next : PickNext p lib H W K A fits cell r m k V R ts x y t bs a n (bound + c) b cap xs e z g
      (l + 1) post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 538#64, u, heap⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have keep := host.keep
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have less : l < xs.length := (List.getElem?_eq_some_iff.mp at_).1
  have fit := state.vector.fit
  have limit := state.vector.small
  unfold largeLimit at limit
  have place := state.vector.cell (i := l) (by omega)
  have item := state.vector.items l e at_
  have spot := spot_place (b := b) (l := l)
  have given := entry.given
  obtain ⟨one, two⟩ := state.here.pair
  obtain ⟨_, slot20, _⟩ := state.vars
  rv_run code' 552
  refine leads_branch (fun best => ?_) fun other => ?_
  · rv_run code' 552 1068
    refine leads_pause (known := fun out => Changes [(r 2 - 344#64, 16)] heap out ∧
      readLE out (r 2 - 344#64) 8 = x ∧ readLE out (r 2 - 336#64) 8 = y)
        ⟨by region, by rv_fact, by rv_fact⟩ fun mid ⟨step, one, two⟩ => ?_
    have slot : Copy heap mid (r 2 - 416#64) (r 2 - 416#64) 8 := changes_copy step
      (List.forall_mem_singleton.mpr (by region))
    replace aim := (read_copied slot).trans aim
    replace state := state.vary (q := u) stack (step.parts (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.tail _ (.head _)), .refl⟩)) state.regs
    clear * - entry room enough state next u26 u2 u9 u21 u22 u23 u24 u25 kept stack threads u8 u20
      u27 one two best aim
    rcases entry.block with ⟨rfl, rfl⟩ | ⟨rfl, rfl, real⟩
    · rw [ite_eq_left rfl]
      exact next _ mid S k _ _ { state with
        cost := Nat.le_add_right_of_le state.cost
        regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_keeps⟩ } ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ (by rv_fact)
            (by rv_fact) ⟨one, two, .inl ⟨rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right real]
      have ⟨host, _⟩ := state.here.saved
      have code' := (entry.act.frozen state.here.run.later) .activateStep
      rv_run code'
      rw [ite_eq_right threads]
      rv_run code'
      refine leads_pause (known := fun out => Changes [(r 2 - 384#64, 8)] mid out ∧
        readLE out (r 2 - 384#64) 8 = e) ⟨by region, by rv_fact⟩ fun out ⟨step, spill⟩ => ?_
      have slot : Copy mid out (r 2 - 416#64) (r 2 - 416#64) 8 := changes_copy step
        (List.forall_mem_singleton.mpr (by region))
      have pair : Copy mid out (r 2 - 344#64) (r 2 - 344#64) 16 := changes_copy step
        (List.forall_mem_singleton.mpr (by region))
      exact pick_hold entry room enough (state.vary stack (step.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .head (by decide)⟩)) ⟨by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)
            ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ real best.symm (by rv_fact)
              (by rv_fact) spill (by rv_fact; rfl) (by rv_fact) (by rv_fact) (by rv_fact) next
  · rv_run code' 552
    refine leads_pause (known := fun out => Changes [(r 2 - 344#64, 16)] heap out ∧
      readLE out (r 2 - 344#64) 8 = 0#64 ∧ readLE out (r 2 - 336#64) 8 = 0#64)
        ⟨by region, by rv_fact, by rv_fact⟩ fun out ⟨step, one, two⟩ => ?_
    have slot : Copy heap out (r 2 - 416#64) (r 2 - 416#64) 8 := changes_copy step
      (List.forall_mem_singleton.mpr (by region))
    exact next _ out S k _ _ { state.vary stack (step.parts (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.tail _ (.head _)), .refl⟩)) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ with
          cost := Nat.le_add_right_of_le state.cost } ⟨by rv_fact, by rv_fact, by rv_fact,
            by rv_fact, by rv_fact⟩ (by rv_fact) (by rv_fact) ⟨one, two, .inl ⟨rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
