import BtcLean.Impl.ISA.X86.Chain.Step.StepFill

/-!
  # The next block in Core's chain activation on x86-64

  Checked claims:
  * `leads_stepPick`: the program takes the next entry from the end of the vector. If the entry is
    the best candidate, the program copies the pointers of the caller to its block.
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
  {a c d k l n cap bound : Nat} {r u : Nat → Word} {g : Flags} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The registers and the variables of the loop that connects blocks. There are `l` more blocks in
the vector at `b`, and the highest one has the height `g`. -/
def RoundRegs (r : Nat → Word) (b : Word) (g l : Nat) (u : Nat → Word) (heap : Memory) : Prop :=
  u 3 = b + BitVec.ofNat 64 (8 * l) ∧ u 14 = r 4 - 296#64 ∧ readLE heap (r 4 - 392#64) 8 = b ∧
    readLE heap (r 4 - 320#64) 4 = BitVec.ofNat 64 g

/-- The two temporary pointers `v` and `w` are null, or they lead to the block of the best
candidate `e`. In this case there is one more reference to the block. -/
def Picked (A : StepPlace) (r : Nat → Word) (e : Word) (k k' : Nat) (v w : Word) (heap : Memory) :
    Prop :=
  readLE heap (r 4 - 296#64) 8 = v ∧ readLE heap (r 4 - 288#64) 8 = w ∧
    (v = 0#64 ∧ w = 0#64 ∧ k' = k ∨
      v = A.block ∧ w = A.control ∧ w ≠ 0#64 ∧ e = A.most ∧ k' = k + 1)

/-- The place of the last entry of the list. -/
private theorem spot_place : b + BitVec.ofNat 64 (8 * (l + 1)) + 18446744073709551608#64 =
    b + BitVec.ofNat 64 (8 * l) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * l) = w
  bv_decide

/-- A 32-bit value in a register. -/
theorem word_twice {v : BitVec 32} : BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 v >>> 0)) = BitVec.setWidth 64 v := by
  bv_decide

/-- What the program does behind the choice of the block. -/
private abbrev PickNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e : Word) (d l : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S' k' v w, Climbing p lib H W K A fits fs r m k' V R ts x y t bs a n bound b cap xs S' q
    out → RoundRegs r b d l q out → q 2 = e → q 12 = w → Picked A r e k k' v w out →
      Leads p lib ⟨coreAMD64ActivateStepBase + 908#64, q, g, out, fs⟩ post

set_option maxRecDepth 65536 in
/-- The program adds a reference to the block of the caller. -/
private theorem pick_hold (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b d l u heap) (real : A.control ≠ 0#64) (best : e = A.most)
    (one : readLE heap (r 4 - 296#64) 8 = A.block) (two : readLE heap (r 4 - 288#64) 8 = A.control)
    (u2 : u 2 = e) (u12 : u 12 = A.control)
    (next : PickNext p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs e d l post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1132#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := state.here.saved.1
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have z := fixed_copy (p := user p) state.here.run.later entry.threads.1.2
  have ⟨shown, _⟩ := entry.threads.1
  have threads := entry.threads.2
  have node := state.here.run.node
  obtain ⟨count, s, mem, part⟩ := entry.calls.counts node real
  have off : Apart (A.control + 8#64, 4) (slotPart r) :=
    ((state.here.run.own (slotPart r) (by simp)).2 s (.tail _ (List.mem_append_right _
      (List.mem_append_right _ mem)))).mono (.trans (.head (by decide)) part)
  x_run code' 1648
  rw [ite_eq_right threads]
  x_run code' 908
  refine leads_pause (known := fun out => Changes [(A.control + 8#64, 4)] heap out ∧
    readLE out (A.control + 8#64) 4 =
      ((readLE heap (A.control + 8#64) 4).setWidth 32 + 1#32).setWidth 64)
        ⟨by region, by x_fact; exact word_twice⟩ fun out ⟨step, value⟩ => ?_
  obtain ⟨z', stage, le⟩ := state.stage
  rw [stage] at node
  have holds := entry.calls.holds node real entry.few step value
  obtain ⟨state, copies⟩ := state.counted mem (.trans (.head (by decide)) part) step
    (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr
      (by region : RV64.Span (writes p) (A.control + 8#64) 4))) holds
        ⟨u4, u5, u15, df⟩ le
  have slots : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 144 := copies (slotPart r) (by simp)
  exact next _ _ out _ (k + 1) _ _ { state with regs := ⟨by x_fact, by x_fact, by x_fact,
    by x_fact⟩ } ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact) ⟨by x_fact,
      by x_fact, .inr ⟨rfl, rfl, real, best, rfl⟩⟩

set_option maxRecDepth 65536 in
/-- The program picks the entry `e` with the height `n` and copies the pointers to its block. -/
theorem leads_stepPick (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u heap)
    (at_ : xs[l]? = some e) (regs : RoundRegs r b d (l + 1) u heap)
    (next : PickNext p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs e d
      (l + 1) post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1085#64, u, g, heap, fs⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have less : l < xs.length := (List.getElem?_eq_some_iff.mp at_).1
  have fit := state.vector.fit
  have limit := state.vector.small
  unfold largeLimit at limit
  have place : Owned (reads p) (writes p) 8 _ := state.vector.cell (i := l) (by omega)
  have item := state.vector.items l e at_
  have spot := spot_place (b := b) (l := l)
  have given := entry.given
  obtain ⟨one, two⟩ := state.here.pair
  have ⟨_, ⟨s1, s2, s3, s4, s5⟩, _⟩ := state.vars
  x_run code' 896 1100
  refine leads_branch (fun best => ?_) fun other => ?_
  · x_run code' 908 1132
    refine leads_pause (known := fun out => Changes [(r 4 - 344#64, 16), (r 4 - 296#64, 16)]
      heap out ∧ readLE out (r 4 - 296#64) 8 = x ∧ readLE out (r 4 - 288#64) 8 = y ∧
        readLE out (r 4 - 392#64) 8 = b ∧ readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 d)
          ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩
            fun mid ⟨step, one, two, begin, aim⟩ => ?_
    replace state := state.vary (q := u) stack (step.parts (List.forall_mem_cons.mpr
      ⟨⟨_, by simp, .refl⟩, List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩⟩)) state.regs
    clear step s1 s2 s3 s4 s5 item place given code'
    rcases entry.block with ⟨rfl, rfl⟩ | ⟨rfl, rfl, real⟩
    · rw [ite_eq_left rfl]
      exact next _ _ mid S k _ _ { state with
        regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } ⟨by x_fact, by x_fact, by x_fact,
          by x_fact⟩ (by x_fact) (by x_fact) ⟨one, two, .inl ⟨rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right real]
      exact pick_hold entry { state with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ }
        ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ real best.symm one two (by x_fact)
          (by x_fact) next
  · x_run code' 908
    refine leads_pause (known := fun out => Changes [(r 4 - 296#64, 16)] heap out ∧
      readLE out (r 4 - 296#64) 8 = 0#64 ∧ readLE out (r 4 - 288#64) 8 = 0#64 ∧
        readLE out (r 4 - 392#64) 8 = b ∧ readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 d)
          ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩
            fun out ⟨step, one, two, begin, aim⟩ => ?_
    exact next _ _ out S k _ _ (state.vary stack (step.parts (List.forall_mem_singleton.mpr
      ⟨_, by simp, .refl⟩)) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩) ⟨by x_fact, by x_fact,
        by x_fact, by x_fact⟩ (by x_fact) (by x_fact) ⟨one, two, .inl ⟨rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.Chain
