import BtcLean.Impl.ISA.RV64.Chain.Step.ForkPath
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPool

/-!
  # The disconnected blocks in a step of Core's chain activation on RV64

  Checked claims:
  * `leads_stepDisconnect`: the program disconnects the blocks above the last common block, from
    the tip down.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell f t x y z : Word} {a c k n total : Nat}
  {r u : Nat → Word} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)} {as : Branch}
  {S : StepPoint} {post : State → Prop}

/-- The program has disconnected blocks, and the first `n` entries of the old chain are still in the
active chain. -/
structure Undoing (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (cell : Word) (c : Nat) (r : Nat → Word) (m : Memory)
    (k : Nat) (V : ChainView) (R ts : List (Word × Nat)) (x y t : Word) (n : Nat) (S : StepPoint)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The memory. -/
  here : StepHere p lib H W K A cell r m V R ts x y S heap
  /-- The registers. -/
  regs : StepRegs K A r t u
  /-- The variables. The program knows whether it has disconnected a block. -/
  vars : ∃ z, StepVars r z heap
  /-- The node has the pool. -/
  stage : S.stage = ⟨k, true⟩
  /-- The verdict is that of a valid block. -/
  valid : S.mode = 0#64 ∧ S.code = 0#64
  /-- The flag for a failed block has not changed. -/
  steady : S.flag = readLE m (r 14) 1
  /-- The program has no block. -/
  blocks : S.blocks = []
  /-- The active chain. -/
  active : S.view.active = V.active.take n
  /-- The candidates and the flags are the same. -/
  alike : Alike K V S.view
  /-- The cost. -/
  cost : S.cost ≤ c * (1 + (V.active.length - n))

/-- The room is enough for a smaller cost. -/
theorem room_less {n total : Nat} (room : ∃ j, H.room m (j + total)) (le : n ≤ total) :
    ∃ j, H.room m (j + n) := by
  obtain ⟨j, all⟩ := room
  exact ⟨j + (total - n), by rwa [Nat.add_assoc, Nat.sub_add_cancel le]⟩

private theorem tip_place (a e : Word) :
    a + (e - a + 18446744073709551608#64) = e - 8#64 := by bv_decide

set_option maxRecDepth 65536 in
/-- The program disconnects the tip `e`. -/
private theorem undo_call (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : c * (2 + (V.active.length - n)) ≤ total)
    (state : Undoing p lib H W K A cell c r m k V R ts x y t n S u heap) (le : n ≤ V.active.length)
    {xs : List Word} {d e : Word} (last : S.view.active = xs ++ [d, e]) (old : d ∈ K.known)
    (tip : e ∈ K.known) (link : K.tree.prev e = d)
    (u1 : u 1 = coreRV64ActivateStepBase + 188#64) (u10 : u 10 = K.state)
    (u11 : u 11 = A.verdict) (u12 : u 12 = A.pool)
    (next : ∀ q out S, Undoing p lib H W K A cell c r m k V R ts x y t (n - 1) S q out →
      q 8 = u 8 → Leads p lib ⟨coreRV64ActivateStepBase + 154#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase, u, heap⟩ post := by
  obtain ⟨here, ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, ⟨z, vars⟩, stage, valid, steady, blocks,
    active, alike, cost⟩ := state
  obtain ⟨stage, view, rest, mode, code, texts, blocks, cost', flag⟩ := S
  dsimp only at *
  obtain ⟨rfl, rfl⟩ := valid
  subst stage blocks
  have stack := entry.stack
  have size : n = xs.length + 2 := by
    have := congrArg List.length active
    rw [last, List.length_append, List.length_take, Nat.min_eq_left le] at this
    exact this.symm
  have more : 2 + (V.active.length - n) = 1 + (V.active.length - (n - 1)) := by omega
  have bound : cost' + c ≤ c * (2 + (V.active.length - n)) := by
    rw [show 2 + (V.active.length - n) = 1 + (V.active.length - n) + 1 by omega, Nat.mul_succ]
    exact Nat.add_le_add_right cost c
  have ready := here.ready u2 (by rw [u1]; decide) stack (room_less room (bound.trans enough))
  refine leads_handed (entry.calls.removes ready u10 u11 u12 here.reason last old tip link)
    here.saved.1.keep fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨live, rfl, active', alike', us, rfl, reason⟩ := step.out
  obtain ⟨here', copies⟩ := here.told u2 step same reason
  have vars := vars.copied (copies (slotPart r) (by simp))
  have ⟨host, _⟩ := here'.saved
  have keep := host.keep
  rw [u1]
  have code' := (entry.act.frozen here'.run.later) .activateStep
  rv_run code' 154
  rw [ite_eq_right live]
  obtain ⟨slot20, slot48, _⟩ := vars
  refine leads_pause (known := fun fin => Changes [(r 2 - 408#64, 8)] out fin ∧
    StepVars r (q 10) fin) ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩
      fun fin ⟨step, vars⟩ => ?_
  refine next q fin _ ⟨here'.stored stack step (List.forall_mem_singleton.mpr (by region)),
    ⟨q2.trans u2, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩, ⟨_, vars⟩, rfl, ⟨rfl, rfl⟩, steady, rfl, ?_, alike.trans alike',
        (more ▸ bound)⟩ (by rv_fact)
  have cut := congrArg (List.take (n - 1)) (last.symm.trans active)
  rw [List.take_take, Nat.min_eq_left (Nat.sub_le n 1)] at cut
  rw [active', ← cut, show n - 1 = xs.length + 1 by omega, List.take_length_add_append]
  rfl

set_option maxRecDepth 65536 in
/-- One round of the loop. The tip is the entry `e`. -/
private theorem undo_round (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (le : n ≤ V.active.length)
    (state : Undoing p lib H W K A cell c r m k V R ts x y t n S u heap) (u8 : u 8 = f)
    {e : Word} (last : S.view.active.getLast? = some e) (live : e ≠ 0#64)
    (more : e ≠ f → c * (2 + (V.active.length - n)) ≤ total ∧
      (∃ xs d, S.view.active = xs ++ [d, e] ∧ d ∈ K.known ∧ e ∈ K.known ∧ K.tree.prev e = d) ∧
        ∀ q out S, Undoing p lib H W K A cell c r m k V R ts x y t (n - 1) S q out → q 8 = f →
          Leads p lib ⟨coreRV64ActivateStepBase + 154#64, q, out⟩ post)
    (done : e = f → ∀ q, Undoing p lib H W K A cell c r m k V R ts x y t n S q heap → q 8 = f →
      Leads p lib ⟨coreRV64ActivateStepBase + 1168#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 154#64, u, heap⟩ post := by
  obtain ⟨here, ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, ⟨z, vars⟩, stage, valid, steady, blocks,
    active, alike, cost⟩ := state
  have stack := entry.stack
  have ⟨host, _⟩ := here.saved
  have keep := host.keep
  have chain := here.run.node.chain
  have fields := chain.fields
  have first := chain.first
  obtain ⟨b, ending, some, shownTip, tipHere, tipGap⟩ := chain.tip last
  rw [← tip_place S.view.array b] at shownTip tipHere
  have code' := (entry.act.frozen here.run.later) .activateStep
  rv_run code' 318
  rw [ite_eq_right some.symm]
  rv_run code' 318
  rw [ite_eq_right live]
  rv_run code' 318
  refine leads_branch (fun same => ?_) fun other => ?_
  · exact done same.symm _ ⟨here, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps⟩, ⟨z, vars⟩, stage, valid, steady, blocks, active, alike,
        cost⟩
        (by rv_fact)
  rv_run code' 318
  obtain ⟨enough, ⟨xs, d, two, old, tip, link⟩, next⟩ := more fun same => other same.symm
  exact undo_call entry room enough ⟨here, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, ⟨z, vars⟩, stage, valid, steady, blocks,
      active, alike, cost⟩ le two old tip link (by rv_fact; rfl)
        (by rv_fact) (by rv_fact) (by rv_fact) fun q out S state q8 =>
          next q out S state (q8.trans (by rv_fact))

/-- The program disconnects blocks until the tip is the entry `f`, which is the entry `a - 1` of the
old chain. -/
theorem leads_stepDisconnect (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (old : BranchAt p as m) (path : V.active = as.path) (past : ∀ e ∈ as.path, e ∈ K.known)
    (some : 0 < a)
    (fork : V.active[a - 1]? = Option.some f)
    (room : ∃ j, H.room m (j + total)) (enough : c * (1 + (V.active.length - a)) ≤ total)
    (low : a ≤ n) (high : n ≤ V.active.length)
    (state : Undoing p lib H W K A cell c r m k V R ts x y t n S u heap) (u8 : u 8 = f)
    (done : ∀ q out S, Undoing p lib H W K A cell c r m k V R ts x y t a S q out → q 8 = f →
      Leads p lib ⟨coreRV64ActivateStepBase + 1168#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 154#64, u, heap⟩ post := by
  induction n generalizing S u heap with
  | zero => omega
  | succ n loop =>
    have lt : n < V.active.length := high
    have at_ : V.active[n]? = Option.some V.active[n] := List.getElem?_eq_getElem lt
    have last : S.view.active.getLast? = Option.some V.active[n] := by
      rw [state.active, List.take_add_one, at_, Option.toList, List.getLast?_append,
        List.getLast?_singleton, Option.some_or]
    have live : V.active[n] ≠ 0#64 := by
      have size : V.active.length = as.length := by rw [path, path_length]
      have tip := path_at (es := as) (size ▸ lt)
      rw [← path, at_] at tip
      rw [Option.some.inj tip]
      exact (old.below n).live entry.host fun none => by
        have := length_below (es := as) (size ▸ lt)
        simp [none] at this
    have unique (same : V.active[n] = f) : n + 1 = a := by
      have := path_inj old (x := V.active[n]) (by rwa [← path]) (by rw [← path, fork, same])
      omega
    refine undo_round entry room high state u8 last live (fun ne => ?_) fun same q state q8 =>
      done q heap S (by rwa [← unique same]) q8
    have less : a ≤ n := by
      refine Nat.le_of_lt_succ (Nat.lt_of_le_of_ne low fun same => ne ?_)
      rw [same, Nat.succ_sub_one, at_] at fork
      exact Option.some.inj fork
    have before : n - 1 < V.active.length := by omega
    have at_' : V.active[n - 1]? = Option.some V.active[n - 1] := List.getElem?_eq_getElem before
    have cut : V.active.take n = V.active.take (n - 1) ++ [V.active[n - 1]] := by
      have := List.take_add_one (l := V.active) (i := n - 1)
      rwa [at_', show n - 1 + 1 = n by omega] at this
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left c (by omega)) enough, ⟨V.active.take (n - 1),
      V.active[n - 1], ?_, ?_, ?_, ?_⟩, fun q out S state q8 =>
        loop less (Nat.le_of_lt lt) state q8⟩
    · rw [state.active, List.take_add_one, at_, cut, List.append_assoc]
      rfl
    · exact past _ (path ▸ List.getElem_mem before)
    · exact past _ (path ▸ List.getElem_mem lt)
    · have size : V.active.length = as.length := by rw [path, path_length]
      have link := path_previous (k := n - 1) old entry.node.chain past (by omega)
      have low := path_at (es := as) (k := n - 1) (by omega)
      have high := path_at (es := as) (k := n - 1 + 1) (by omega)
      rw [← path, at_'] at low
      rw [← path, show n - 1 + 1 = n by omega, at_] at high
      rw [Option.some.inj low, Option.some.inj high, ← link, show n - 1 + 1 = n by omega]

end BtcLean.Impl.ISA.RV64.Chain
