import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.X86.FinalCheck
import BtcLean.Impl.ISA.X86.LoopMiddle
import BtcLean.Impl.ISA.X86.PayToHashFar

/-!
  # Step checks the output script of a P2SH input on x86-64

  At the end of the output script Step clears the altstack, counts the script
  and calls CheckErrorCondition.

  Checked claims:
  * Without a true item on the top of the stack the loop returns an error.
  * Else Step goes on, and the engine still holds the saved stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Holds Owned)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View engineWrites movedWords)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link q : Word}
  {items its : List Item} {d : Nat} {S : Scripts} {s : State} {v : View} {p : Permissions}
  {H : GoHeap} {a : StackArea} {I : Word → Prop} {vm main g : Word} {start : Memory}

/-- The flag of BIP342 that asks for a clean stack is not in the flag word of a
check. -/
theorem flag_clear (flags : Script.Flags) : (Spend.flagWord flags).getLsbD 5 = false := by
  cases flags
  decide +revert +kernel

/-- The main stack of the engine as the object of a stack method. -/
theorem _root_.BtcLean.Impl.ISA.X86.PayToHash.Engine.owned
    (e : PayToHash.Engine p H a I m vm main (v.fields main)) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0) : Owned p H a I (vm + 288) main 1003 m where
  fixed := ⟨e.source 288 8 (by decide), by
    rw [show vm + 288 + 16 = vm + word 304 by rw [BitVec.add_assoc]; rfl]
    exact e.source 304 8 (by decide)⟩
  write := write.field 288 24 (by decide)
  count := by
    rw [show vm + 288 + 8 = vm + word 296 by rw [BitVec.add_assoc]; rfl]
    exact e.part 296 8 (by decide)
  array := e.table
  apart := (e.apart.field 288 24 (by decide)).flip
  lined := ⟨by
    have := lined.1
    bv_omega, lined.2⟩
  small := by decide

/-- What CheckErrorCondition may change does not matter for what it reads. -/
theorem known_check (e : PayToHash.Engine p H a I m vm main (v.fields main))
    (f : GoFrame p H a g I start m) (top : 24 ≤ a.top) (index : v.index = 2)
    (count : v.count = word 2) (clean : v.flags.getLsbD 5 = false)
    (one : GoSpent H a.sp [(a.sp + word 8, 16)] 0 m heap) :
    FinalCheck.Behind vm heap ∧ FinalCheck.Rules p vm heap false false := by
  have read (off k : Nat) (x : Word) (mem : (off, k, x) ∈ v.fields main) (fits : off + k ≤ 440) :
      readLE heap (vm + word off) k = x := by
    have source := e.source off k fits
    refine (one.read source.2.1 fun r mem i lt => ?_).trans (e.holds _ mem)
    obtain rfl := List.mem_singleton.mp mem
    exact f.held.off_high (source.2.2.2 i lt) (by omega)
  refine ⟨?_, ?_, read 424 8 0 (by simp) (by decide), .inl rfl⟩
  · unfold FinalCheck.Behind
    have one : readLE heap (vm + 136) 8 = v.count := read 136 8 _ (by simp) (by decide)
    have two : readLE heap (vm + 152) 8 = v.index := read 152 8 _ (by simp) (by decide)
    rw [one, two, count, index]
    decide
  · have := read 0 4 v.flags (.head _) (by decide)
    rw [show vm + word 0 = vm from BitVec.add_zero _] at this
    rw [this]
    exact clean

/-- From the end of the output script to the return of CheckErrorCondition. -/
theorem judges (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (second : j.pl.index = 1 ∧ j.pl.count = 2)
    (marked : readLE s.mem (j.pl.vm + 82) 1 = 1) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0)
    (limit : readLE s.mem (j.pl.vm + 144) 8 = 2) (saved : Saved j.p w.I s.mem j.pl.vm q items)
    (canonical : link.toNat < 2 ^ 47) (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need)
    (rich : 2 * j.H.charge 24 ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (fun t =>
      (¬TopTrue false w.st.stack ∧ Broke j w link s t) ∨
      (TopTrue false w.st.stack ∧
        Runs (btcdAMD64EngineStepBase + word 655) (w.a.sp - word 248) w.g t ∧ t.regs 0 = 0 ∧
        ∃ v : View, (v.list = j.pl.table ∧ v.count = 2 ∧ v.limit = 2) ∧
          (v.index = 2 ∧ v.ordinal = 0 ∧ v.counted = 0) ∧ v.items ≤ 1000 ∧
          Middle j w (btcdAMD64ExecuteLoopBase + word 31) (outer s.mem (w.a.sp - word 248)) q items
            v (2 * j.H.charge 24) s.mem t.mem)) s := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) (outer s.mem (w.a.sp - word 248))) := held_turn
  have enough : 2 * j.H.charge 24 ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  have code := N.code _ _ h.extra
  have clear := N.clear _ _ h.extra
  have check := C _ _ h.extra
  have user := clear.needs.slices.user
  have e0 : Engine j.p w.I j.ctx j.pl s.mem := h.holds.engine
  refine (clears_alt clear h N.deep top closed (by omega) run self keeps).bind
    fun t ⟨run1, k1, spent1, none1⟩ => ?_
  change Served j.p lib _ t
  obtain ⟨its, K⟩ := h.closed closed marked (N.version _ _ h.extra) plain N.base.2 top spent1 none1
  have wide1 : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) s.mem t.mem :=
    spent1.wider (fun q mem => by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  have same1 := (h.stretch (turn_spent (advance_turn wide1))).1
  have M0 : Middle j w (btcdAMD64ExecuteLoopBase + word 31) (outer s.mem (w.a.sp - word 248)) q
      items (viewOf t.mem j.pl.vm its.length) (j.H.charge 24) s.mem t.mem :=
    ⟨h, k1, K.engine, advance_turn wide1, saved.kept (fun x mem => ⟨mem, same1 x mem⟩) K.saved
      e0.read.1⟩
  refine Served.block (PayToHash.Tail.judge held_turn ⟨k1, .refl⟩ K.engine (fun _ mem => mem)
    code.step user (by omega) run1 (K.list.2.2.trans (by rw [second.1]; rfl)))
    fun t2 ⟨m2, b2, e2, at2, r0, r3⟩ => ?_
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 24 ≤ 8 + turnLayout.top := by decide
  have inside := e2.enter b2.kept at2 inner tall
  have hidden := at2.hidden b2.kept.frame (by omega)
  have wide2 := b2.widen (qs := engineWrites j.pl.vm j.pl.main)
    fun _ mem => List.mem_append_left _ mem
  have M1 := M0.went wide2 e2 rfl
  have count : ({viewOf t.mem j.pl.vm its.length with
      ordinal := 0, counted := 0, index := 2} : View).count = word 2 :=
    K.list.2.1.trans (by rw [second.2])
  have enter := at2.enter b2.kept.frame check.code inner tall (by decide)
  have rows := ((b2.turn (b2.kept.entered at2 (by omega))).far (.owned K.engine.table)
    (PayToHash.moved_clear K.engine.apart.flip)).2
  have place : j.pl.vm + 288 + 8 = j.pl.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have holds : Holds t2.mem (j.pl.vm + 288) j.pl.main 1003 its := {
    table := inside.holds (288, 8, j.pl.main) (by simp)
    count := by
      rw [place]
      exact inside.holds (296, 8, word its.length) (by simp [viewOf])
    limit := by
      rw [show j.pl.vm + 288 + 16 = j.pl.vm + 304 by rw [BitVec.add_assoc]; rfl]
      exact inside.holds (304, 8, word 1003) (by simp)
    rows := ScriptStack.rows_iff.mp (K.stack.2.2.1.kept fun off n fits =>
      rows off n (by have := K.few; omega))
    room := by have := K.few; omega }
  have room2 := M1.spent.grown.room
  have room3 := hidden.grown.room
  refine (FinalCheck.check_run (final := false) (clean := false) enter check (by omega) r0 r3
    e0.read (fun heap one => known_check inside enter.frame le_rfl rfl count
      ((congrArg (·.getLsbD 5) K.flags).trans (flag_clear _)) one)
    (inside.owned e0.write ⟨e0.lined.1, e0.lined.2.1⟩) holds
    (fun x mem => item_kept (K.stack.2.2.2 x mem) fun x mem => ⟨mem, (same1 x mem).symm⟩)
    (by have := K.few; omega) (by omega)).bind fun u ⟨back, judged, effect⟩ => ?_
  change Served j.p lib _ u
  have ⟨effect, b3⟩ := wide2.rebase.settle at2 (by omega) effect (fun q mem => ?_) (fun q mem => ?_)
    (held.away (by decide)) (held.under (by decide))
  · have at_ := at2.back back
    let n := (readLE u.mem (j.pl.vm + 296) 8).toNat
    have value : readLE u.mem (j.pl.vm + 296) 8 = word n := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e3 := e2.resized (n := 16) (F := ({viewOf t.mem j.pl.vm its.length with
        ordinal := 0, counted := 0, index := 2, items := n} : View).fields j.pl.main) b2.kept
      (by simpa only [ScriptStack.ranges, place] using effect) value (held.under (by decide))
      rfl rfl
    have M2 := M1.went b3 e3 rfl
    rw [show j.H.charge 24 + 0 + (0 + j.H.charge 24) = 2 * j.H.charge 24 by omega] at M2
    rcases judged with ⟨yes, zero, _, left⟩ | ⟨no, bad⟩
    · rw [← K.eq] at yes
      have small : n ≤ 1000 := by
        have eq := left.count
        rw [place] at eq
        have := K.few
        dsimp only [n]
        rw [eq, word, BitVec.toNat_ofNat, List.length_tail]
        omega
      exact .done (.inr ⟨yes, at_, zero, {viewOf t.mem j.pl.vm its.length with
        ordinal := 0, counted := 0, index := 2, items := n}, ⟨K.list.1, count, K.limit.trans limit⟩,
        ⟨rfl, rfl, rfl⟩, small, M2⟩)
    · rw [← K.eq] at no
      exact (M2.breaks N.toTurnCode top canonical hold rfl (.inl rfl) at_ bad).mono
        fun t broke => .inl ⟨no, broke⟩
  · simp only [ScriptStack.ranges, place, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(j.pl.vm + 296, 8), by simp, .refl _⟩
    exact ⟨(j.pl.main, 24 * 1003), by simp, .refl _⟩
  simp only [ScriptStack.ranges, place, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact e2.part 296 8 (by decide)
  exact e2.table

end BtcLean.Impl.ISA.X86.Loop
