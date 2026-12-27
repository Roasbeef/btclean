import BtcLean.Impl.ISA.RV64.Chain.Step.StepDisconnect
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPath
import BtcLean.Impl.ISA.X86.Chain.Step.StepPool

/-!
  # The disconnected blocks in a step of Core's chain activation on x86-64

  Checked claims:
  * `leads_stepDisconnect`: the program disconnects the blocks above the last common block, from
    the tip down.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs b t x y : Word} {a c k n total : Nat}
  {r u : Nat → Word} {g : Flags} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {as : Branch}
  {S : StepPoint} {post : State → Prop}

/-- The program has disconnected blocks, and the first `n` entries of the old chain are still in the
active chain. -/
structure Undoing (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fs : Word) (c : Nat) (r : Nat → Word) (m : Memory)
    (k : Nat) (V : ChainView) (R ts : List (Word × Nat)) (x y t : Word) (n : Nat) (S : StepPoint)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The memory. -/
  here : StepHere p lib H W K A fs r m V R ts x y S heap
  /-- The registers. -/
  regs : StepRegs K r t u
  /-- The variables. The program knows whether it has disconnected a block. -/
  vars : ∃ z, StepVars A r z heap
  /-- The node has the pool. -/
  stage : S.stage = ⟨k, true, 0⟩
  /-- The verdict is that of a valid block. -/
  valid : S.mode = 0#64 ∧ S.code = 0#64
  /-- The flag for a failed block has not changed. -/
  steady : S.flag = readLE m (r 8) 1
  /-- The program has no block. -/
  blocks : S.blocks = []
  /-- The active chain. -/
  active : S.view.active = V.active.take n
  /-- The candidates and the flags are the same. -/
  alike : Alike K V S.view
  /-- The cost. -/
  cost : S.cost ≤ c * (1 + (V.active.length - n))

/-- The program has stored a return address and set other registers. -/
theorem Undoing.pushed {q : Nat → Word} {mid : Memory}
    (h : Undoing p lib H W K A fs c r m k V R ts x y t n S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968))
    (step : Changes [(r 4 - 400#64, 8)] mid heap) (regs : StepRegs K r t q) :
    Undoing p lib H W K A fs c r m k V R ts x y t n S q heap :=
  { h with
    here := h.here.stored stack step (List.forall_mem_singleton.mpr (.inr (by region)))
    regs := regs
    vars := h.vars.imp fun _ vars => vars.copied (changes_copy step
      (List.forall_mem_singleton.mpr (by region))) }

set_option maxRecDepth 65536 in
/-- The program disconnects the tip `e`. -/
private theorem undo_call {o : Nat → Word}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : c * (2 + (V.active.length - n)) ≤ total)
    (state : Undoing p lib H W K A fs c r m k V R ts x y t n S o heap) (le : n ≤ V.active.length)
    {xs : List Word} {d e : Word} (last : S.view.active = xs ++ [d, e]) (old : d ∈ K.known)
    (tip : e ∈ K.known) (link : K.tree.prev e = d) (regs : CallRegs K r t u)
    (ret : readLE heap (r 4 - 400#64) 8 = 4307937#64) (u7 : u 7 = K.state)
    (u6 : u 6 = A.verdict) (u2 : u 2 = A.pool)
    (next : ∀ q g out S, Undoing p lib H W K A fs c r m k V R ts x y t (n - 1) S q out →
      q 3 = u 3 → Leads p lib ⟨coreAMD64ActivateStepBase + 283#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase, u, g, heap, fs⟩ post := by
  have ⟨u4, _, _, df⟩ := regs
  obtain ⟨here, _, ⟨z, vars⟩, stage, valid, steady, blocks, active, alike, cost⟩ := state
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
  have ready := here.ready stack u4 (callee_link u4 ret) df (room_less room (bound.trans enough))
  refine leads_handed (entry.calls.removes ready u7 u6 u2 here.reason last old tip link)
      here.saved.1.keep
    fun q g out q4 kept df' keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨live, rfl, active', alike', us, rfl, reason⟩ := step.out
  obtain ⟨here', copies⟩ := here.told u4 step same reason
  have vars := vars.copied (copies (slotPart r) (by simp))
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := here'.saved
  have after := regs.back q4 kept df'
  have ⟨q4', q5, q15, _⟩ := after
  have q3 : q 3 = u 3 := by x_fact
  rw [u4, ret]
  have code' := (entry.act.frozen here'.run.later) .activateStep
  x_run code' 283
  rw [ite_eq_right live]
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, pool, _⟩ := vars
  refine leads_pause (known := fun fin => Changes [(r 4 - 313#64, 1)] out fin ∧
    ∃ z, StepVars A r z fin) ⟨by region, _, ⟨by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact⟩, by x_fact, rfl⟩ fun fin ⟨step, vars⟩ => ?_
  refine next _ _ fin ⟨⟨k, true, 0⟩, V', R', 0#64, 0#64, us, [], cost' + c, flag⟩
    ⟨here'.stored stack step (List.forall_mem_singleton.mpr (.inl (by region))),
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, vars, rfl, ⟨rfl, rfl⟩, steady, rfl, ?_,
      alike.trans alike', (more ▸ bound)⟩ (by x_fact)
  have cut := congrArg (List.take (n - 1)) (last.symm.trans active)
  rw [List.take_take, Nat.min_eq_left (Nat.sub_le n 1)] at cut
  rw [active', ← cut, show n - 1 = xs.length + 1 by omega, List.take_length_add_append]
  rfl

set_option maxRecDepth 65536 in
/-- One round of the loop. The tip is the entry `e`. -/
private theorem undo_round (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (le : n ≤ V.active.length)
    (state : Undoing p lib H W K A fs c r m k V R ts x y t n S u heap) (u3 : u 3 = b)
    {e : Word} (last : S.view.active.getLast? = some e) (live : e ≠ 0#64)
    (more : e ≠ b → c * (2 + (V.active.length - n)) ≤ total ∧
      (∃ xs d, S.view.active = xs ++ [d, e] ∧ d ∈ K.known ∧ e ∈ K.known ∧ K.tree.prev e = d) ∧
        ∀ q g out S, Undoing p lib H W K A fs c r m k V R ts x y t (n - 1) S q out → q 3 = b →
          Leads p lib ⟨coreAMD64ActivateStepBase + 283#64, q, g, out, fs⟩ post)
    (done : e = b → ∀ q g, Undoing p lib H W K A fs c r m k V R ts x y t n S q heap → q 3 = b →
      Leads p lib ⟨coreAMD64ActivateStepBase + 496#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 283#64, u, g, heap, fs⟩ post := by
  have here := state.here
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨z, ⟨most, verdict, trace, given, flag⟩, pool, _⟩ := state.vars
  have stack := entry.stack
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := here.saved
  have chain := here.run.node.chain
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := chain.fields
  have first := chain.first
  obtain ⟨d, ending, some, shownTip, tipHere, tipGap⟩ := chain.tip last
  have shownTip : Shown (reads p) 8 (d - 8#64, 8) := shownTip
  have code' := (entry.act.frozen here.run.later) .activateStep
  x_run code' 297 496
  rw [ite_eq_right some.symm]
  x_run code' 310 496
  refine leads_branch (fun same => ?_) fun other => ?_
  · exact done same.symm _ _
      { state with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ }
      (by x_fact)
  x_run code' 319 496
  rw [ite_eq_right live]
  x_run code'
  obtain ⟨enough, ⟨xs, d, two, old, tip, link⟩, next⟩ := more fun same => other same.symm
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4307937#64) ⟨by region, by x_fact⟩ fun out ⟨push, ret⟩ => ?_
  exact undo_call entry room enough (state.pushed stack push ⟨u4, u5, u15, df⟩) le two old
    tip link
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret (by x_fact) (by x_fact) (by x_fact)
      fun q g out S state q3 => next q g out S state (q3.trans (by x_fact))

/-- The program disconnects blocks until the tip is the entry `b`, which is the entry `a - 1` of the
old chain. -/
theorem leads_stepDisconnect (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (old : BranchAt (user p) as m) (path : V.active = as.path)
    (past : ∀ e ∈ as.path, e ∈ K.known) (some : 0 < a)
    (fork : V.active[a - 1]? = Option.some b)
    (room : ∃ j, H.room m (j + total)) (enough : c * (1 + (V.active.length - a)) ≤ total)
    (low : a ≤ n) (high : n ≤ V.active.length)
    (state : Undoing p lib H W K A fs c r m k V R ts x y t n S u heap) (u3 : u 3 = b)
    (done : ∀ q g out S, Undoing p lib H W K A fs c r m k V R ts x y t a S q out → q 3 = b →
      Leads p lib ⟨coreAMD64ActivateStepBase + 496#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 283#64, u, g, heap, fs⟩ post := by
  induction n generalizing S u g heap with
  | zero => omega
  | succ n loop =>
    have lt : n < V.active.length := high
    have at_ : V.active[n]? = Option.some V.active[n] := List.getElem?_eq_getElem lt
    have last : S.view.active.getLast? = Option.some V.active[n] := by
      rw [state.active, List.take_add_one, at_, Option.toList, List.getLast?_append,
        List.getLast?_singleton, Option.some_or]
    have live : V.active[n] ≠ 0#64 := by
      obtain ⟨given, _⟩ := path_entry (p := user p) old (by rw [← path]; exact at_)
      have shown : Shown (reads p) 8 (V.active[n], 28) := given.shown
      exact entry.host.live (by region)
    have unique (same : V.active[n] = b) : n + 1 = a := by
      have := path_inj old (x := V.active[n]) (by rwa [← path]) (by rw [← path, fork, same])
      omega
    refine undo_round entry room high state u3 last live (fun ne => ?_) fun same q g state q3 =>
      done q g heap S (by rwa [← unique same]) q3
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
      V.active[n - 1], ?_, ?_, ?_, ?_⟩, fun q g out S state q3 =>
        loop less (Nat.le_of_lt lt) state q3⟩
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

end BtcLean.Impl.ISA.X86.Chain
