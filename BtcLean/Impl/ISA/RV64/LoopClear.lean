import BtcLean.Impl.ISA.LoopAdvance
import BtcLean.Impl.ISA.LoopScratch
import BtcLean.Impl.ISA.RV64.LoopNextCode
import BtcLean.Impl.ISA.RV64.LoopRounds
import BtcLean.Impl.ISA.RV64.MethodDropNone
import BtcLean.Impl.ISA.RV64.MethodDropRun
import BtcLean.Impl.ISA.ScriptStackEngine

/-!
  # Step clears the altstack at the end of a script on RV64

  Step passes the depth of the altstack to DropN and ignores the result.

  Checked claims:
  * If no conditional is open, then the altstack is empty after the call, and
    the frames of Step and of the loop are as before.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Method
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link back : Word} {cost : Nat} {rs : List (Word × Nat)}

/-- The words of the altstack that DropN changes. -/
def altWords (pl : Place) : List (Word × Nat) := [(pl.vm + 328, 8), (pl.alt, 24 * 1000)]

/-- The saved words of Step and of the loop survive a call from Step. -/
theorem kept_frames (f : GoFrame j.p j.H w.a w.g w.I m m) (deep : 256 ≤ w.a.depth)
    (top : 40 ≤ w.a.top)
    (spent : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: rs) cost m heap)
    (clear : ∀ x, ¬w.a.Off x → Outside rs x) (keeps : Keeps back j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Keeps back j.pl.vm w.a.sp heap ∧ Holding link j.pl.vm w.a.sp heap := by
  have at_ (off n : Nat) (place : off + n ≤ 8 ∨ 48 ≤ off) (high : off + n ≤ 256 + 40) :
      readLE heap (w.a.sp - word 256 + word off) n = readLE m (w.a.sp - word 256 + word off) n :=
    spent_word f (by decide) deep spent clear place (by omega)
  have up (off : Nat) : w.a.sp - word 256 + word (256 + off) = w.a.sp + word off := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have zero (x : Word) : x + word 0 = x := BitVec.add_zero x
  have k0 := at_ 0 8 (.inl le_rfl) (by decide)
  have h0 := at_ (256 + 0) 8 (.inr (by decide)) (by decide)
  have h32 := at_ (256 + 32) 8 (.inr (by decide)) (by decide)
  rw [zero] at k0
  rw [up, zero] at h0
  rw [up] at h32
  exact ⟨⟨k0.trans keeps.1, (at_ 248 8 (.inr (by decide)) (by decide)).trans keeps.2.1,
    (at_ 264 8 (.inr (by decide)) (by decide)).trans keeps.2.2⟩, h0.trans hold.1,
    h32.trans hold.2⟩

/-- What Step needs to clear the altstack. -/
structure ClearCode (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- Step. -/
  step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep)
  /-- DropN. -/
  drop : Linked p I m (btcdRV64DropNBase, btcdRV64DropN)
  /-- The removal of one item, and the errors. -/
  needs : StackNeeds p lib H I m

/-- The altstack as the object of a stack method. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.altObject {k d : Nat} (h : Ready j w m)
    (deep : k + d ≤ w.a.depth) (fits : 24 ≤ k) (even : k % 8 = 0) :
    ∃ items, w.st.altStack = items.map Multisig.Item.bytes ∧
      ScriptStack.Owned j.p j.H (w.a.callee k d 24) w.I (j.pl.vm + 320) j.pl.alt 1000 m ∧
      ScriptStack.Holds m (j.pl.vm + 320) j.pl.alt 1000 items := by
  have e := h.holds.engine
  obtain ⟨items, eq, st⟩ := h.holds.altStack
  have own (i : Nat) {q : Word × Nat}
      (at_ : (cells j.pl w.conds w.room j.ctx.sigVersion)[i]? = some q) :
      GoOwned j.p j.H (w.a.callee k d 24) w.I q.1 q.2 m :=
    (h.holds.owned q (List.mem_of_getElem? at_)).callee h.frame deep (by omega)
  have fixed3 : Span w.I (j.pl.vm + 304) 24 := e.fixed (j.pl.vm + 304, 24) (by simp [fixedWords])
  have fixed4 : Span w.I (j.pl.vm + 336) 16 := e.fixed (j.pl.vm + 336, 16) (by simp [fixedWords])
  have one : Span w.I (j.pl.vm + 320) 8 := by
    have := fixed3.field 16 8 (by decide)
    rwa [BitVec.add_assoc] at this
  have two : Span w.I (j.pl.vm + 320 + 16) 8 := by
    have := fixed4.field 0 8 (by decide)
    rw [BitVec.add_assoc] at this ⊢
    exact this
  have cap : j.pl.vm + 320 + 16 = j.pl.vm + 336 := by rw [BitVec.add_assoc]; rfl
  have count : j.pl.vm + 328 = j.pl.vm + 320 + 8 := by rw [BitVec.add_assoc]; rfl
  refine ⟨items, eq, ?_, .ofStacked st count e.alt.1 (by rw [cap]; exact e.alt.2)⟩
  refine .ofParts (h.frame.callee deep (by omega) even) (e.read.field 320 24 (by decide))
    (e.write.field 320 24 (by decide)) ⟨one, two⟩ count (own 2 rfl) (own 6 rfl) ?_ ⟨?_, e.lined.2.2⟩
    (by decide)
  · have := List.pairwise_iff_getElem.mp h.holds.apart 2 6 (by simp [cells, openWords])
      (by simp [cells, openWords]) (by decide)
    exact Apart.reads (n := 8) this
  · have := e.lined.1
    rw [BitVec.toNat_add]
    simp
    omega

/-- All items go. -/
theorem drops_all {α : Type} (xs : List α) : StackMoves.drops xs.length xs = some [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- Step clears the altstack at the end of a script. -/
theorem clears (code : ClearCode j.p lib j.H w.I m) (h : Ready (j.under 256) w m)
    (need : 248 ≤ j.need) (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (room : j.H.charge 24 ≤ j.H.room m) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g)
    (self : r 5 = j.pl.vm) (keeps : Keeps back j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t => t.pc = btcdRV64EngineStepBase + word 292 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ Keeps back j.pl.vm w.a.sp t.mem ∧
      Holding link j.pl.vm w.a.sp t.mem ∧
      GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m t.mem ∧
      readLE t.mem (j.pl.vm + 328) 8 = 0) ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨items, eq, own, held⟩ := h.altObject (k := 256) (d := w.a.depth - 256) (by omega)
    (by decide) rfl
  replace held : ScriptStack.Holds m (j.pl.vm + 320) j.pl.alt 1000 items := held
  have at_ : j.pl.vm + 320 + 8 = j.pl.vm + 328 := by rw [BitVec.add_assoc]; rfl
  have few : items.length ≤ 1000 := held.room
  have open_ : readLE m (j.pl.vm + 360) 8 = 0 := by
    have : readLE m (j.pl.vm + 360) 8 = word w.st.conditions.length := h.holds.record.2.1
    rwa [closed] at this
  have clear : ∀ x, ¬w.a.Off x → Outside (altWords j.pl) x := fun x near r mem =>
    h.holds.cells_off x near r (by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact List.mem_of_getElem? (i := 2) rfl
      · exact List.mem_of_getElem? (i := 6) rfl)
  refine Served.block (Stepping.closes code.step.2.2 code.step.1 self e.read e.lined.1 open_)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, at1, count1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 at1 count1 mem1
  subst pc1 mem1
  have count : r1 11 = word items.length := by
    rw [count1]
    rw [← at_]
    exact held.count
  have enter : GoEnter j.p j.H (w.a.depth - 256) 24 btcdRV64DropNBase btcdRV64DropN w.I m1
      ⟨btcdRV64DropNBase, r1, m1⟩ := by
    refine ⟨rfl, code.drop.2.2, by change r1 1 &&& ~~~1 = r1 1; rw [link1]; decide, ?_⟩
    change GoFrame _ _ ⟨r1 2, _, _⟩ (r1 27) _ _ _
    rw [sp1, g1, stack, thread]
    exact h.frame.callee (by omega) (by omega) rfl
  have finish {cost : Nat} {t : State} (le : cost ≤ j.H.charge 24)
      (returned : Back ⟨btcdRV64DropNBase, r1, m1⟩ t)
      (spent : GoSpent j.H (r1 2) (altWords j.pl ++ [(r1 2 + 8, 16)]) cost m1 t.mem)
      (none : readLE t.mem (j.pl.vm + 328) 8 = 0) :
      t.pc = btcdRV64EngineStepBase + word 292 ∧
        t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ Keeps back j.pl.vm w.a.sp t.mem ∧
        Holding link j.pl.vm w.a.sp t.mem ∧
        GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m1 t.mem ∧
        readLE t.mem (j.pl.vm + 328) 8 = 0 := by
    have sp1' : r1 2 = w.a.sp - word 256 := sp1.trans stack
    rw [sp1'] at spent
    have wide : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: altWords j.pl)
        (j.H.charge 24) m1 t.mem := by
      refine ⟨⟨spent.grown.live, by have := spent.grown.room; omega⟩, fun x safe away =>
        spent.kept x safe fun q mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact away q (.tail _ mem)
      · obtain rfl := List.mem_singleton.mp mem
        exact Nat.le_trans (show 16 ≤ 40 by decide) (away _ (.head _))
    obtain ⟨k, l⟩ := kept_frames h.frame (by omega) top wide clear keeps hold
    exact ⟨returned.1.trans link1, returned.2.1.trans sp1', returned.2.2.trans
      (g1.trans thread), k, l, spent_up h.frame (by decide) (by omega) wide, none⟩
  by_cases none : items.length = 0
  · refine (Drop.drop_none enter code.drop code.needs.errors (by omega) (by
      change (r1 11).truncate 32 = 0#32
      rw [count, none]
      decide) room).mono fun t ⟨returned, _, spent⟩ => ?_
    refine finish le_rfl returned (spent.wider (fun q mem => List.mem_append_right _ mem) le_rfl) ?_
    refine (spent.read ?_ ?_).trans (count1.symm.trans (by rw [count, none]; rfl))
    · change Span (j.H.Safe (r1 2) m1) _ _
      rw [sp1, stack, ← at_]
      exact own.count.safe
    · intro q mem i lt
      obtain rfl := List.mem_singleton.mp mem
      have fr := h.frame.callee (k := 256) (d := w.a.depth - 256) (top := 24) (by omega) (by omega)
        rfl
      have far := fr.held.off_high (own.count.off.2 i lt) (off := 8) (n := 16)
        (show 8 + 16 ≤ 24 by decide)
      change 16 ≤ (_ - (r1 2 + 8)).toNat
      rw [sp1, stack, ← at_]
      exact far
  · refine (Drop.drop_run (k := items.length) (stk := j.pl.vm + 320) enter code.drop code.needs
      (by omega) (at1) (by
        change (r1 11).truncate 32 = _
        rw [count, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)])
      (by omega) (by omega) (by
        change ScriptStack.Owned _ _ ⟨r1 2, _, _⟩ _ _ _ _ _
        rw [sp1, stack]
        exact own) held room).mono fun t ⟨returned, out⟩ => ?_
    rw [drops_all] at out
    obtain ⟨_, _, left, spent⟩ := out
    refine finish (Nat.zero_le _) returned ?_ ?_
    · rwa [ScriptStack.ranges, at_] at spent
    · rw [← at_]
      exact left.count

end BtcLean.Impl.ISA.RV64.Loop
