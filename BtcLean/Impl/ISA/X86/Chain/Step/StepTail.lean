import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.X86.Chain.Step.StepBlocks
import BtcLean.Impl.ISA.X86.Chain.Step.StepDisconnect
import BtcLean.Impl.ISA.X86.Chain.Step.StepDone

/-!
  # The end of a step of Core's chain activation on x86-64

  After the last block the program puts the transactions of disconnected blocks back into the pool
  of waiting transactions and updates the warnings. Then it returns its memory.

  Checked claims:
  * `leads_stepTail`: the function returns one, and the chain selection stays as it is.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs b t v x y : Word}
  {c cap k bound total : Nat} {r u o : Nat → Word} {f g : Flags} {m mid heap : Memory}
  {V : ChainView} {R ts : List (Word × Nat)} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The program has stored a return address and set other registers. -/
private theorem end_pushed {q : Nat → Word}
    (h : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u mid)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968))
    (step : Changes [(r 4 - 400#64, 8)] mid heap) (regs : StepRegs K r t q) :
    StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S q heap := by
  have below : Part (r 4 - 400#64, 8) (stepStack r) := by region
  have off : Apart (stepStack r) (b, 8 * cap) := vector_apart fun s mem => by
    rw [← h.blocks] at mem
    exact (h.here.run.own s (List.mem_append_left _ mem)).2 _ (.head _)
  exact { h with
    here := h.here.stored stack step (List.forall_mem_singleton.mpr (.inr below))
    regs := regs
    vars := h.vars.imp fun _ vars => vars.copied (changes_copy step
      (List.forall_mem_singleton.mpr (by region)))
    vector := h.vector.past (.changes step (List.forall_mem_singleton.mpr (used_part
      (h.here.run.node.owned _ (.head _)) below))) (List.forall_mem_singleton.mpr (by region))
        (List.forall_mem_singleton.mpr (off.mono below)) (by simp) }

/-- What the program does at the address `v` after some calls that did not change the chain
selection. -/
private abbrev EndNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fs : Word) (r : Nat → Word) (m : Memory) (k : Nat)
    (V : ChainView) (R ts : List (Word × Nat)) (x y t : Word) (bound : Nat) (b : Word) (cap : Nat)
    (xs : List Word) (S : StepPoint) (v : Word) (post : State → Prop) : Prop :=
  ∀ q g out S', StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S' q out →
    Calm K S.view S'.view → S'.flag = S.flag → Leads p lib ⟨v, q, g, out, fs⟩ post

/-- A function that does not change the chain selection. It returns to the address `v`. -/
private theorem end_call {pc : Word} {out : NodeClaim} {more : (Nat → Word) → Prop}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S o heap)
    (regs : CallRegs K r t u) (ret : readLE heap (r 4 - 400#64) 8 = v) (small : v.toNat < 2 ^ 47)
    (call : CallReady p H W K m c 1048576 S.stage S.view S.rest [] u heap →
      Performs p lib H W K c 1048576 S.view S.rest [] pc u g heap fs out)
    (rests : ∀ {q i' V' R' E' heap}, out q i' V' R' E' heap →
      more q ∧ Rests K S.stage S.view [] q i' V' R' E' heap)
    (next : ∀ q g fin S', StepEnd p lib H W K A fs r m k V R ts x y t (bound + c) b cap xs S' q
      fin → Calm K S.view S'.view → S'.flag = S.flag → more q → Keeps saved q u →
        Leads p lib ⟨v, q, g, fin, fs⟩ post) :
    Leads p lib ⟨pc, u, g, heap, fs⟩ post := by
  have ⟨u4, _, _, df⟩ := regs
  have ready := state.here.bare (c := c) entry.stack u4 (callee_link u4 ret small) df
    (room_less room (Nat.le_trans (Nat.add_le_add_right state.cost c) enough))
  refine leads_handed (call ready) state.here.saved.1.keep
    fun q g out q4 kept df' keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨result, rest⟩ := rests step.out
  obtain ⟨state', calm⟩ := state.quiet (q' := q) u4 { step with out := rest } same
    (regs.back q4 kept df')
  rw [u4, ret]
  exact next q g out _ state' calm rfl result kept

set_option maxRecDepth 65536 in
/-- The program updates the warnings. -/
private theorem end_warn (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap)
    (next : EndNext p lib H W K A fs r m k V R ts x y t (bound + c) b cap xs S 4309069#64 post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1461#64, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4309069#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
  exact end_call (more := fun _ => True) entry room enough (end_pushed state stack push state.regs)
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret (by decide) (fun ready =>
      entry.calls.warns ready (by x_fact)) (fun rest => ⟨trivial, rest⟩)
        fun q g fin S' state calm flag _ _ => next q g fin S' state calm flag

/-- The length of the active chain in the form of the program. -/
private theorem list_size {a : Word} {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 ((a + BitVec.ofNat 64 (8 * n) - a).sshiftRight 3)) =
      BitVec.ofNat 64 n := by
  rw [add_sub_cancel_left, eighth (by omega), (height_form small).1]

set_option maxRecDepth 65536 in
/-- The program compares the pool of waiting transactions with the set of coins. The arguments are
in callee-saved registers during the first call. -/
private theorem end_check (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c ≤ total)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap)
    (u12 : u 12 = A.waiting) (live : A.waiting ≠ 0#64)
    (next : EndNext p lib H W K A fs r m k V R ts x y t (bound + c + c) b cap xs S 4309061#64
      post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1424#64, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have chain := state.here.run.node.chain
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := chain.fields
  have first := chain.first
  have last := chain.last
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4309047#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
  refine end_call (more := fun q => q 0 = A.coins) entry room (Nat.le_of_add_right_le enough)
    (end_pushed state stack push state.regs) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret
      (by decide) (fun ready => entry.calls.finds ready (by x_fact)) id
        fun q g fin S' state calm flag q0 kept => ?_
  have q12 : q 12 = A.waiting := by x_fact
  have q3 : q 3 = BitVec.ofNat 64 S'.view.active.length := by
    rw [kept 3 (by decide), calm.1]
    simp only [↓readPut]
    exact list_size chain.short
  clear * - entry room enough state calm flag q0 q3 q12 live next stack
  have ⟨u4, u5, u15, df⟩ := state.regs
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] fin e ∧
    readLE e (r 4 - 400#64) 8 = 4309061#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
  exact end_call (more := fun _ => True) entry room enough (end_pushed state stack push state.regs)
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret (by decide) (fun ready => entry.calls.checks
      ready live (by x_fact) (by x_fact) (by x_fact)) (fun rest => ⟨trivial, rest⟩)
        fun q g out S'' state calm' flag' _ _ => next q g out S'' state
          ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩ (flag'.trans flag)

set_option maxRecDepth 65536 in
/-- The program loads the pointer to the pool of waiting transactions at the offset 1415, and it
does so at the offset 1850 too. -/
private theorem end_wait (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c ≤ total)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap)
    (next : EndNext p lib H W K A fs r m k V R ts x y t (bound + c + c) b cap xs S 4309061#64 post)
    (at_ : v = coreAMD64ActivateStepBase + 1415#64 ∨ v = coreAMD64ActivateStepBase + 1850#64) :
    Leads p lib ⟨v, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := state.regs
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  obtain ⟨shown, value⟩ := entry.calls.waits state.here.run.node
  have shown : Shown (reads p) 8 (K.state + 40#64, 8) := shown
  have done (q : Nat → Word) (g : Flags) (regs : StepRegs K r t q) :
      Leads p lib ⟨4309061#64, q, g, heap, fs⟩ post := next q g heap S { state with
    regs := regs
    cost := (Nat.le_add_right_of_le (Nat.le_add_right_of_le state.cost)) } ⟨rfl, .refl⟩ rfl
  rcases at_ with rfl | rfl
  · x_run code' 1424 1461
    exact leads_branch (fun none => done _ _ ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩)
      fun live => end_check entry room enough { state with regs := ⟨by x_fact, by x_fact, by x_fact,
        by x_fact⟩ } (by x_fact) live next
  · x_run code' 1424 1461
    refine leads_branch (fun none => ?_) fun live => ?_
    · x_run code' 1461
      exact done _ _ ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
    · exact end_check entry room enough { state with regs := ⟨by x_fact, by x_fact, by x_fact,
        by x_fact⟩ } (by x_fact) live next

set_option maxRecDepth 65536 in
/-- If the program has disconnected blocks, it puts their transactions back into the pool of waiting
transactions. Then it checks this pool and updates the warnings. -/
private theorem end_updates (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c + c + c ≤ total)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap)
    (next : EndNext p lib H W K A fs r m k V R ts x y t (bound + c + c + c + c) b cap xs S
      4309069#64 post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨z, _, place, slot⟩ := state.vars
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have warn : EndNext p lib H W K A fs r m k V R ts x y t (bound + c + c + c) b cap xs S 4309061#64
      post := fun q g out S' state calm flag => end_warn entry room enough state
    fun q g out S'' state calm' flag' => next q g out S'' state
      ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩ (flag'.trans flag)
  x_run code' 1415 1832
  refine leads_branch (fun zero => ?_) fun live => ?_
  · exact end_wait entry room (Nat.le_of_add_right_le (Nat.le_of_add_right_le enough))
      { state with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ }
        (fun q g out S' state calm flag => warn q g out S' { state with
          cost := Nat.le_add_right_of_le state.cost } calm flag) (.inl rfl)
  · x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
      readLE e (r 4 - 400#64) 8 = 4309450#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
    refine end_call (more := fun _ => True) entry room (Nat.le_of_add_right_le
      (Nat.le_of_add_right_le (Nat.le_of_add_right_le enough))) (end_pushed state stack push
        state.regs) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret (by decide) (fun ready => ?_)
          (fun rest => ⟨trivial, rest⟩) fun q g out S' state calm flag _ _ => end_wait entry room
            (Nat.le_of_add_right_le enough) state (fun q g out S'' state calm' flag' =>
              warn q g out S'' state ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩
                (flag'.trans flag)) (.inr rfl)
    refine state.stage.elim fun z stage => ?_
    rw [stage.1] at ready ⊢
    exact entry.calls.refills ready (by x_fact) (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The program returns the block of the vector. -/
private theorem end_delete (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap)
    (next : ∀ q g out, StepHere p lib H W K A fs r m V R ts x y { S with blocks := [] } out →
      q 4 = r 4 - 392#64 → Forward q → q 13 = 1#64 → readLE out (r 4 - 368#64) 8 = A.pool →
        Leads p lib ⟨coreAMD64ActivateStepBase + 432#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨4309069#64, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨z, _, place, _⟩ := state.vars
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  have stack := entry.stack
  have cover := entry.cover
  have first := state.vector.first
  have edge := state.vector.edge
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code' 432 1490
  rcases state.vector.live with ⟨rfl, zero⟩ | ⟨pos, real, live⟩
  · rw [ite_eq_left zero]
    have here := state.here
    refine next _ _ heap ?_ (by x_fact) (by x_fact) (by x_fact) place
    rwa [show { S with blocks := [] } = S by rw [← show S.blocks = [] from state.blocks]]
  · rw [ite_eq_right real]
    have mine : S.blocks = [(b, 8 * cap)] := by
      rw [state.blocks, vectorBlocks, ite_eq_right pos.ne']
    have limit := state.vector.small
    unfold largeLimit at limit
    have low : Part (r 4 + 18446744073709547120#64, 4096) (stepStack r) := by region
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
      readLE e (r 4 - 400#64) 8 = 4309105#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
    have held := end_pushed state stack push state.regs
    have start : Frozen (user p) e0 e0 := fun _ _ => rfl
    rcases held.vector.live with ⟨none, _⟩ | ⟨_, _, live⟩
    · omega
    x_heap (leads_delete (n := 8 * cap) cover.heaps (size := by x_fact; simp)
      (small := by omega) (block := live)) with v fin same' kept' release
    have newer := held.here.release (new := []) (.release release) same'
      (List.forall_mem_singleton.mpr low) (List.forall_mem_singleton.mpr (by dsimp only; omega))
        (by simp [mine]) (by simp) (by simp)
    have slots : Copy e0 fin (r 4 - 392#64) (r 4 - 392#64) 144 := keeps_copy kept'
      (held.here.run.own (slotPart r) (by simp)).1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((List.pairwise_append.mp held.here.off).2.2 (b, 8 * cap) (by simp [mine])
          (slotPart r) (by simp)), by region⟩)
    have ⟨_, _, place, _⟩ := held.vars
    have code' := (entry.act.frozen newer.run.later) .activateStep
    x_run code' 432
    exact next _ _ fin newer (by x_fact) (by x_fact) (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The program restores the registers and returns. -/
private theorem end_return {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (saved : StepSaved p lib fs r m heap) (later : Later (user p) m heap) (u4 : u 4 = r 4 - 392#64)
    (df : Forward u) (u13 : u 13 = 1#64) (keeps : H.Keeps (stepRanges r K A V R ts) m heap)
    (done : ∀ q, q 0 = 1#64 → out q heap) :
    Leads p lib ⟨4308042#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64ActivateStepBase, r, f, m, fs⟩ (stepRanges r K A V R ts) out) := by
  have stack := entry.stack
  have link := entry.link
  have top := entry.top
  obtain ⟨host, _, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := (entry.act.frozen later) .activateStep
  x_run code' 454
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) keeps (done _ (by x_fact))

/-- The destructor of the pool for the transactions of disconnected blocks returns, and so does the
program. -/
private theorem end_closed {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : S.cost + c ≤ total)
    (here : StepHere p lib H W K A fs r m V R ts x y S heap) (stage : S.Open k)
    (blocks : S.blocks = []) (valid : S.mode = 0#64 ∧ S.code = 0#64) (u4 : u 4 = r 4 - 400#64)
    (df : Forward u) (u13 : u 13 = 1#64) (u7 : u 7 = A.pool)
    (ret : readLE heap (r 4 - 400#64) 8 = 4308042#64)
    (done : ∀ q fin V' R', q 0 = 1#64 → StepDone p H W K A r m k V R ts x y
      { S with view := V', rest := R', cost := S.cost + c } fin → Calm K S.view V' → out q fin) :
    Leads p lib ⟨4979312#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64ActivateStepBase, r, f, m, fs⟩ (stepRanges r K A V R ts) out) := by
  have ready := here.bare (c := c) entry.stack u4 (callee_link u4 ret) df (room_less room enough)
  obtain ⟨z, stage, _⟩ := stage
  have news : z = S.stage.news := by rw [stage]
  rw [stage, news] at ready
  refine leads_handed (entry.calls.closes ready u7) here.saved.1.keep
    fun q g fin q4 kept df' keeps ⟨i, V', R', E', step⟩ same => ?_
  obtain ⟨saved, calm, result⟩ := here.done entry.pool blocks valid u4 step same
  rw [u4, ret]
  exact end_return entry saved result.later (by x_fact) df'
    ((kept 13 (by decide)).trans u13) result.moved.keeps
      fun q' one => done q' fin V' R' one result calm

set_option maxRecDepth 65536 in
/-- The program destroys the pool, and it returns. -/
private theorem end_close {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : S.cost + c ≤ total)
    (here : StepHere p lib H W K A fs r m V R ts x y S heap) (stage : S.Open k)
    (blocks : S.blocks = []) (valid : S.mode = 0#64 ∧ S.code = 0#64) (u4 : u 4 = r 4 - 392#64)
    (df : Forward u) (u13 : u 13 = 1#64) (place : readLE heap (r 4 - 368#64) 8 = A.pool)
    (done : ∀ q fin V' R', q 0 = 1#64 → StepDone p H W K A r m k V R ts x y
      { S with view := V', rest := R', cost := S.cost + c } fin → Calm K S.view V' → out q fin) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 432#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64ActivateStepBase, r, f, m, fs⟩ (stepRanges r K A V R ts) out) := by
  have stack := entry.stack
  have code' := (entry.act.frozen here.run.later) .activateStep
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4308042#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
  exact end_closed entry room enough (here.stored stack push (List.forall_mem_singleton.mpr
    (.inr (by region)))) stage blocks valid (by x_fact) (by x_fact) (by x_fact) (by x_fact) ret done

/-- After the last block the program updates the pool of waiting transactions and the warnings,
returns its memory, and returns one. The chain selection stays. -/
theorem leads_stepTail {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c + c + c + c ≤ total)
    (state : StepEnd p lib H W K A fs r m k V R ts x y t bound b cap xs S u heap)
    (done : ∀ q fin S', q 0 = 1#64 → StepDone p H W K A r m k V R ts x y S' fin →
      Calm K S.view S'.view → S'.flag = S.flag → S'.cost ≤ bound + c + c + c + c + c →
        out q fin) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64ActivateStepBase, r, f, m, fs⟩ (stepRanges r K A V R ts) out) :=
  end_updates entry room (Nat.le_of_add_right_le enough) state
    fun _ _ _ S' state calm flag => end_delete entry state fun _ _ _ here q4 df q13 place =>
      end_close (S := { S' with blocks := [] }) entry room
        (Nat.le_trans (Nat.add_le_add_right state.cost c) enough) here state.stage rfl state.valid
          q4 df q13 place fun q fin _ _ q0 result calm' => done q fin _ q0 result
            ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩ flag (Nat.add_le_add_right state.cost c)

end BtcLean.Impl.ISA.X86.Chain
