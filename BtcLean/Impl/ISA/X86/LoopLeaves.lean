import BtcLean.Impl.ISA.LoopEntry
import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.X86.FinalCheck
import BtcLean.Impl.ISA.X86.LoopHalted

/-!
  # The end of btcd's loop on x86-64

  After the last script the loop calls CheckErrorCondition and returns its
  result.

  Checked claims:
  * The loop returns nil if and only if the final stack meets the rule.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- The words that change at the end of the loop: the frame of the loop below its
return address, and the words of a change between two scripts. -/
def endWords (sp : Word) (pl : Place) : List (Word × Nat) := (sp, 24) :: turnWords pl

/-- The loop returned to its caller. The result is nil if and only if the stack
meets the rule. -/
structure Left (j : Job) (w : Turn) (link : Word) (ex : List (Word × Nat)) (clean : Bool)
    (stack : List (List UInt8)) (m : Memory) (t : State) : Prop where
  /-- The control state. -/
  run : Runs link (w.a.sp + word 40) w.g t
  /-- The verdict. -/
  verdict : t.regs 0 = 0 ↔ TopTrue clean stack
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (ex ++ endWords w.a.sp j.pl) cost m t.mem
  /-- The stack area and the inputs. -/
  frame : GoFrame j.p j.H w.a w.g w.I t.mem t.mem
  /-- The inputs keep their bytes. -/
  same : ∀ x, w.I x → t.mem x = m x
  /-- The frames of the callers keep their words. -/
  words : ∀ off, 24 ≤ off → off + 8 ≤ w.a.top →
    readLE t.mem (w.a.sp + word off) 8 = readLE m (w.a.sp + word off) 8

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {t : State} {link : Word}
  {S : Scripts} {clean : Bool} {d : Nat} {items : List Item}
  {ex : List (Word × Nat)}

private theorem up (sp : Word) (k : Nat) : sp + 8 + word k = sp + word (8 + k) := by
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem hole (sp : Word) : sp + 8 - 8 = sp := BitVec.add_sub_cancel _ _

/-- The place at the end of the last script, as the opcode proofs see it. -/
abbrev endVisit (w : Turn) : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩

/-- The frame and the inputs after the last script. -/
theorem Halted.kept (h : Halted j w link ex items m t) :
    (∀ x, w.I x → t.mem x = m x) ∧ GoFrame j.p j.H w.a w.g w.I t.mem t.mem := by
  obtain ⟨_, spent⟩ := h.spent
  have all := h.primed.spread h.free spent
  exact ⟨all.1, all.2.1⟩

/-- The loop calls the check of the final stack. -/
theorem Halted.asks (h : Halted j w link ex items m t) (user : Canonical j.p) (top : 64 ≤ w.a.top)
    (loop : Linked j.p w.I t.mem (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop)) :
    CheckedArrives j.p t fun u =>
      Runs btcdAMD64CheckErrorConditionBase w.a.sp w.g u ∧ u.regs 0 = j.pl.vm ∧ u.regs 3 = 1 ∧
        readLE u.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 56 ∧
        Changes [(w.a.sp, 8)] t.mem u.mem := by
  have frame := h.kept.2
  have zero : w.a.sp + word 0 = w.a.sp := BitVec.add_zero _
  have slot : UserSpan j.p.writable (w.a.sp + 8 - 8) 8 := by
    rw [hole]
    have := user.write (frame.held.high (off := 0) (n := 8) frame.held.write (by omega))
    rwa [zero] at this
  refine arrives_mono (Rounds.checks (vm := j.pl.vm) loop.2.2 loop.1 h.run h.reply.1 h.reply.2
    (user.read (frame.held.high (off := 8) (n := 40) frame.held.read (by omega)))
    (by rw [up]; exact h.hold.2) slot) fun u ⟨⟨run1, mem1⟩, self1, last1⟩ => ?_
  rw [hole] at run1 mem1
  refine ⟨run1, self1, last1, ?_, ?_⟩
  · rw [mem1]
    exact Scan.read_eight _ _ _
  · rw [mem1]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _

/-- The stack for the check. -/
theorem Halted.stage {heap : Memory} (h : Halted j w link ex items m t) (top : 64 ≤ w.a.top)
    (writes : Changes [(w.a.sp, 8)] t.mem heap) :
    GoFrame j.p j.H w.a w.g w.I heap heap ∧ (∀ x, w.I x → heap x = m x) ∧
      j.H.Grown 0 t.mem heap ∧ Handler.Stage (ground j (endVisit w) heap) w.a heap ∧
      Handler.Items (ground j (endVisit w) heap) items heap := by
  obtain ⟨same, frame⟩ := h.kept
  have ready := h.primed
  have e : Engine j.p w.I j.ctx j.pl m := ready.holds.engine
  obtain ⟨_, spent⟩ := h.spent
  have away : ∀ x, w.a.Off x → heap x = t.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact frame.held.off_base off (by omega)
  have frame1 := area_frame frame away
  have grown1 := area_grown frame.held away
  have same1 : ∀ x, w.I x → heap x = m x := fun x mem =>
    (away x (frame.off x mem)).trans (same x mem)
  have old : Handler.Stage (ground j (endVisit w) m) w.a m := ready.holds.stage ready.frame
  have off_ {o : Word} {n : Nat} (own : GoOwned j.p j.H w.a w.I o n t.mem) :
      ∀ x, Hits (o, n) x → heap x = t.mem x := by
    intro x hit
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact away _ (own.off.2 i lt)
  have depth : GoOwned j.p j.H w.a w.I (j.pl.vm + 296) 8 t.mem := old.depth.after spent.grown
  have rows : GoOwned j.p j.H w.a w.I j.pl.main (24 * j.pl.rows) t.mem := old.rows.after spent.grown
  refine ⟨frame1, same1, grown1, old.rebase frame1 same1 (spent.grown.trans grown1),
    stacked_kept h.held (fun x mem => ⟨mem, away x (frame.off x mem)⟩)
      (read_first (off_ depth) (e.read.field 296 8 (by decide)).1 le_rfl) (off_ rows)
      (show j.pl.main.toNat + 24 * j.pl.rows ≤ 2 ^ 64 by have := rows.read.1; omega)⟩

/-- The check of the final stack, seen from the loop. It changes nothing but the words of the
loop, so the premises on the engine may use every other byte in use. -/
theorem Halted.judges {u : State} (h : Halted j w link ex items m t)
    (code : FinalCheck.CheckCode j.p lib j.H d w.I u.mem) (top : 64 ≤ w.a.top)
    (deep : 232 + d ≤ w.a.depth ∧ 296 ≤ w.a.depth) (room : j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, j.H.Safe w.a.sp t.mem x → w.a.Off x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm heap true clean)
    (run : Runs btcdAMD64CheckErrorConditionBase w.a.sp w.g u) (self : u.regs 0 = j.pl.vm)
    (last : u.regs 3 = 1) (back : readLE u.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 56)
    (writes : Changes [(w.a.sp, 8)] t.mem u.mem) :
    Served j.p lib (fun q => Runs (btcdAMD64ExecuteLoopBase + word 56) (w.a.sp + 8) w.g q ∧
      (q.regs 0 = 0 ↔ TopTrue clean (items.map Item.bytes)) ∧
      GoSpent j.H w.a.sp [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows), (w.a.sp + 8, 16)]
        (j.H.charge 24) u.mem q.mem) u := by
  obtain ⟨frame1, same1, grown1, stage, st⟩ := h.stage top writes
  obtain ⟨_, spent⟩ := h.spent
  obtain ⟨-, frame⟩ := h.kept
  have ready := h.primed
  have e : Engine j.p w.I j.ctx j.pl m := ready.holds.engine
  have small := h.held.2.1
  have wide := e.wide.2
  have away : ∀ x, w.a.Off x → u.mem x = t.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact frame.held.off_base off (by omega)
  have holds := stage.holds st
  have owned := stage.owned (d := w.a.depth) (top := 24) e.write le_rfl (by omega)
  have sp := run.stack
  have g := run.thread
  have enter : GoEnter j.p j.H w.a.depth 24 FinalCheck.here btcdAMD64CheckErrorCondition w.I
      u.mem u :=
    ⟨by rw [sp, g]; exact run, code.code.2.2, by rw [sp, back]; decide,
      by rw [sp, g]; exact frame1.enter le_rfl (by omega)⟩
  have still {o : Word} {n : Nat} (mem : (o, n) ∈ stillWords j.pl.vm) :
      GoOwned j.p j.H w.a w.I o n t.mem := (ready.holds.still (o, n) mem).after spent.grown
  have amount : RV64.Span w.I (j.pl.vm + 416) 8 := e.fixed (j.pl.vm + 416, 8) (by simp [fixedWords])
  have known (heap : Memory)
      (one : GoSpent j.H w.a.sp [(w.a.sp + word 8, 16)] 0 u.mem heap) :
      FinalCheck.Behind j.pl.vm heap ∧ FinalCheck.Rules j.p j.pl.vm heap true clean := by
    have kept {o : Word} {n : Nat} (own : GoOwned j.p j.H w.a w.I o n t.mem) :
        ∀ x, Hits (o, n) x → heap x = t.mem x := by
      intro x hit
      obtain ⟨i, lt, rfl⟩ := hit.offset
      refine (one.kept _ ((own.safe.2 i lt).grown grown1) fun r mem => ?_).trans
        (away _ (own.off.2 i lt))
      obtain rfl := List.mem_singleton.mp mem
      exact frame.held.off_high (own.off.2 i lt) (by omega)
    have others (x : Word) (safe : j.H.Safe w.a.sp t.mem x) (off : w.a.Off x) :
        heap x = t.mem x :=
      (one.kept x (safe.grown grown1) fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact frame.held.off_high off (by omega)).trans (away x off)
    refine ⟨?_, rules heap others (fields_same e.read.1 amount
      (fun x mem => others x (frame.safe x mem) (frame.off x mem)) fun r mem =>
        kept (o := r.1) (n := r.2) (still mem))⟩
    obtain ⟨i, k, at_, count, le, lim⟩ := h.index
    have list := still (o := j.pl.vm + 128) (n := 40) (.head _)
    have two : readLE heap (j.pl.vm + 152) 8 = word i := by
      have := read_part (kept list) list.read.1 (off := 24) (k := 8) (show 24 + 8 ≤ 40 by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans at_
    have three : readLE heap (j.pl.vm + 136) 8 = word k := by
      have := read_part (kept list) list.read.1 (off := 8) (k := 8) (show 8 + 8 ≤ 40 by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans count
    unfold FinalCheck.Behind
    rw [two, three, StackWords.word_int (by omega), StackWords.word_int (by omega)]
    exact Int.ofNat_le.mpr le
  refine (FinalCheck.check_run (final := true) (clean := clean) enter code deep self last e.read
    (by rw [sp]; exact known) (by rw [sp]; exact owned) holds st.2.2.2 (by omega) (by
      have := grown1.room
      omega)).mono fun q ⟨back1, judged, effect⟩ => ⟨?_, ?_, ?_⟩
  · have : Runs _ _ _ q := back1
    rwa [sp, g, back] at this
  · rcases judged with ⟨yes, zero, _, _⟩ | ⟨no, some⟩
    · exact ⟨fun _ => yes, fun _ => zero⟩
    · exact ⟨fun zero => absurd zero some, fun yes => absurd yes no⟩
  · rw [sp] at effect
    have := effect.spent
    simp only [ScriptStack.ranges, List.cons_append, List.nil_append] at this
    rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 by rw [BitVec.add_assoc]; rfl] at this

/-- The loop checks the final stack and returns. -/
theorem Halted.leaves (h : Halted j w link ex items m t) (N : TurnCode j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (top : 64 ≤ w.a.top) (deep : 232 + d ≤ w.a.depth ∧ 296 ≤ w.a.depth)
    (canonical : link.toNat < 2 ^ 47) (room : j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, j.H.Safe w.a.sp t.mem x → w.a.Off x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm heap true clean) :
    Served j.p lib (Left j w link ex clean (items.map Item.bytes) m) t := by
  have ready := h.primed
  obtain ⟨_, turn⟩ := h.spent
  obtain ⟨same, frame⟩ := h.kept
  have extra := j.steady _ _ _ t.mem ready.extra fun x mem => ⟨mem, same x mem⟩
  have user := (N.clear _ _ extra).needs.slices.user
  have zero : w.a.sp + word 0 = w.a.sp := BitVec.add_zero _
  refine Served.block (h.asks user top (N.loop _ _ extra))
    fun u ⟨run1, self1, last1, back1, writes⟩ => ?_
  obtain ⟨frame1, same1, grown1, -⟩ := h.stage top writes
  have extra1 := j.steady _ _ _ u.mem ready.extra fun x mem => ⟨mem, same1 x mem⟩
  refine (h.judges (C _ _ extra1) top deep room rules run1 self1 last1 back1 writes).bind
    fun q ⟨run2, verdict, spent2⟩ => ?_
  have stage := ready.holds.stage ready.frame
  have depth : GoOwned j.p j.H w.a w.I (j.pl.vm + 296) 8 t.mem := stage.depth.after turn.grown
  have rows : GoOwned j.p j.H w.a w.I j.pl.main (24 * j.pl.rows) t.mem :=
    stage.rows.after turn.grown
  have more : GoSpent j.H w.a.sp (endWords w.a.sp j.pl) (j.H.charge 24) u.mem q.mem := by
    refine ⟨spent2.grown, fun x safe out => spent2.kept x safe fun r mem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact out _ (by simp [endWords, turnWords])
    · exact out _ (by simp [endWords, turnWords])
    · exact Inside.outside (r := (w.a.sp + 8, 16)) (q := (w.a.sp, 24))
        ⟨8, rfl, show 8 + 16 ≤ 24 by decide⟩ (out _ (.head _))
  have store : GoSpent j.H w.a.sp (endWords w.a.sp j.pl) 0 t.mem u.mem := by
    refine ⟨grown1, fun x safe out => writes x fun r mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact Inside.outside (r := (w.a.sp, 8)) (q := (w.a.sp, 24))
      ⟨0, zero.symm, show 0 + 8 ≤ 24 by decide⟩ (out _ (.head _))
  have total := ((turn.wider (qs := ex ++ endWords w.a.sp j.pl) (fun q mem =>
    (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
      List.mem_append_right _ (.tail _ mem)) le_rfl).trans
    (store.wider (fun _ => List.mem_append_right _) le_rfl)).trans
    (more.wider (fun _ => List.mem_append_right _) le_rfl)
  have wide := turn.wider (qs := ex ++ stretchWords j w) (fun q mem =>
    (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
      List.mem_append_right _ (turn_stretch mem)) le_rfl
  have frame2 : GoFrame j.p j.H w.a w.g w.I u.mem q.mem := by
    refine spent2.frame frame1 fun x mem r one => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact depth.apart x mem
    · exact rows.apart x mem
    · exact frame.held.off_high (off := 8) (frame.off x mem) (by omega)
  have loop2 := N.loop _ _ (j.steady _ _ _ q.mem extra1 fun x mem => ⟨mem, frame2.same x mem⟩)
  have words : ∀ off, 24 ≤ off → off + 8 ≤ w.a.top →
      readLE q.mem (w.a.sp + word off) 8 = readLE m (w.a.sp + word off) 8 := by
    intro off low high
    refine (spent2.read (frame1.slot high) fun r one => ?_).trans (.trans ?_
      (ready.spread_word h.free wide (by omega) high))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · exact (depth.frame frame high).flip
      · exact (rows.frame frame high).flip
      · exact frame.clear (l := 8) (n := 16) (by omega) high (by omega)
    · refine writes.read fun r one => ?_
      obtain rfl := List.mem_singleton.mp one
      have := frame.clear (l := 0) (n := 8) (off := off) (k := 8) (by omega) high (by omega)
      rw [zero] at this
      exact this
  have link2 : readLE q.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up, words 32 (by decide) (by omega), ← h.hold.1]
    exact (ready.spread_word h.free wide (by decide) (by omega)).symm
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (frame2.held.high (off := 8) (n := 40) frame2.held.read (by omega))
  refine Served.block (Rounds.leaves loop2.2.2 loop2.1 run2 area
    (by rwa [link2])) fun t ⟨run3, value, mem⟩ => .done ⟨?_, ?_, ⟨_, by rw [mem]; exact total⟩,
      by rw [mem]; exact frame2.rebase, fun x one => ?_, by rw [mem]; exact words⟩
  · rwa [link2, up] at run3
  · rw [value]
    exact verdict
  · rw [mem]
    exact (frame2.same x one).trans (same1 x one)

/-- The loop checks the stack that the last script left and returns. -/
theorem Ended.leaves (h : Ended j w link m t) (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (top : 64 ≤ w.a.top) (deep : 232 + d ≤ w.a.depth ∧ 296 ≤ w.a.depth)
    (canonical : link.toNat < 2 ^ 47) (room : j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, w.I x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm heap true clean) :
    Served j.p lib (Left j w link [] clean w.st.stack m) t := by
  obtain ⟨items, eq, halted⟩ := h.halted
  rw [eq]
  exact halted.leaves N.toTurnCode C top deep canonical room fun heap one => rules heap
    fun x mem => one x (halted.kept.2.safe x mem) (halted.kept.2.off x mem)

end BtcLean.Impl.ISA.X86.Loop
