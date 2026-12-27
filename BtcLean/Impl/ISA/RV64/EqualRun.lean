import BtcLean.Impl.ISA.LoopEqual
import BtcLean.Impl.ISA.RV64.EqualBlocks
import BtcLean.Impl.ISA.RV64.MethodCompares
import BtcLean.Impl.ISA.RV64.MethodEqualNeeds
import BtcLean.Impl.ISA.RV64.MethodNumber

/-!
  # btcd's OP_EQUAL on RV64

  The function removes two items from the main stack, compares them and pushes
  the answer. OP_EQUALVERIFY calls it as well.

  Checked claims:
  * From its entry to its return opcodeEqual replaces the two top items by the
    Boolean value that says whether they are equal.
  * It returns an error for a stack with fewer than two items.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Handler (Answer Ground Pushed)
open BtcLean.Impl.ISA.Loop (equalRule item_kept)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (encodeBool)

variable {G : Ground} {lib : Library} {sp main link ptr y : Word}
  {depth d cost more len fee : Nat} {first m heap : Memory}
  {xs : List Item} {x : Item} {s : State} {L : Layout} {l : Fields}

/-- Changes of the frame and of the stack spare the bytes that were free at the
entry. -/
theorem StackStage.spares
    (b : OnMain G L (ranges (G.vm + 288) G.main G.rows) sp depth first l cost xs first)
    (e : GoSpent G.H sp (ranges (G.vm + 288) G.main G.rows ++ L.area sp) more m heap)
    (live : G.H.live m y) (free : ¬G.H.live first y) : heap y = m y := by
  have f := b.stage.kept.frame
  have off := f.used.free_off f.held free
  refine e.kept y (GoHeap.fresh_safe f.used.whole free live) fun r mem => ?_
  simp only [ranges, Layout.area, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact b.owned.count.clear free
  · exact b.owned.array.clear free
  · exact f.held.off_base off (show L.frame ≤ L.top by unfold Layout.top; omega)
  exact f.held.off_high off (show L.frame + 8 + L.args ≤ L.top from le_rfl)

namespace EqualOp

/-- The function knows the answer and pushes it. -/
theorem answers {bit : Bool}
    (b : OnMain G layout (ranges (G.vm + 288) G.main G.rows) sp depth first
      (saved ptr G.vm link len) 0 xs s.mem)
    (needs : EqualNeeds G.p lib G.H d G.I G.start) (deep : d ≤ depth)
    (even : link &&& ~~~1 = link) (seen : ∀ x ∈ xs, x.At G.p G.I G.start)
    (run : Runs (here + 108) sp G.g s) (answer : s.regs 10 = if bit then 1 else 0)
    (free : xs.length < G.rows) (room : G.H.charge 1 ≤ G.H.room first) :
    Served G.p lib (fun t => Runs link (sp + word 120) G.g t ∧
      Answer G first (.ok (encodeBool bit :: xs.map Item.bytes)) (t.regs 10) t.mem ∧
      Stage G.p G.H layout (ranges (G.vm + 288) G.main G.rows) sp G.g depth G.I G.start first
        (saved ptr G.vm link len) (G.H.charge 1) t.mem) s := by
  have code := needs.code
  have quiet := needs.stack.slices.quiet
  cases bit with
  | false =>
    refine .block (falsity b.stage.kept code run answer) fun t ⟨run, r5, r10, same⟩ => ?_
    rw [← same] at b
    refine .block (pushes (x := ⟨0, 0, []⟩) b code quiet even run r10 r5 r5 free)
      fun u ⟨run, r10, last⟩ => .done ⟨run, ?_, last.stage.weaken (Nat.zero_le _)⟩
    rw [r10]
    refine Pushed.answer ⟨fun _ => False, ⟨0, 0, []⟩, nofun, rfl,
      last.holds.stacked (count_at _).symm fun z mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨⟨by simp, nofun⟩, nofun, by simp, by simp, by simp⟩
    exact item_kept (seen z mem) fun y mine => ⟨.inl mine, last.stage.kept.frame.same y mine⟩
  | true =>
    refine .block (truth b.stage.kept code run answer) fun t ⟨at_, r10⟩ => ?_
    have grown := b.stage.effect.grown
    refine b.stage.kept.make needs.makes at_ needs.makeJump needs.make deep (by decide)
      needs.type r10 (by have := grown.room; change 0 + G.H.charge 1 ≤ _; omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) fun u run k own fresh => ?_
    refine .block (mark k code run own fresh) fun v ⟨run, r5, r10, stored, alive, k⟩ => ?_
    have c := b.turn k
    have new : ¬G.H.live s.mem (u.regs 10) := by
      simpa [word] using fresh 0 (by decide)
    refine .block (pushes (x := ⟨u.regs 10, 1, [1]⟩)
      { c with stage := ⟨c.stage.kept, .refl⟩ } code quiet even run r10 r5 r5 free)
      fun w ⟨run, r10, last⟩ => .done ⟨run, ?_, ?_⟩
    · rw [r10]
      refine Pushed.answer ⟨(· = u.regs 10), ⟨u.regs 10, 1, [1]⟩, ?_, rfl,
        last.holds.stacked (count_at _).symm fun z mem => ?_⟩
      · rintro _ rfl
        exact ⟨last.stage.effect.grown.live _ alive, fun old => new (grown.live _ old)⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · have b0 : OnMain G layout (ranges (G.vm + 288) G.main G.rows) sp depth s.mem
          (saved ptr G.vm link len) 0 xs s.mem := { b with stage := ⟨b.stage.kept, .refl⟩ }
        have same := b0.spares last.stage.effect alive new
        refine ⟨⟨own.read.1, fun i lt => ?_⟩, fun i lt => ?_, by simp, le_rfl, by simp⟩
        · obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
          exact ⟨own.read.2 0 (by decide), .inr (BitVec.add_zero _)⟩
        obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
        have one := stored 0 (by decide)
        simp only [word, BitVec.add_zero] at one ⊢
        exact same.trans one
      exact item_kept (seen z mem) fun y mine => ⟨.inl mine, last.stage.kept.frame.same y mine⟩
    refine ({ last.stage with
      effect := c.stage.effect.trans last.stage.effect } : Stage ..).weaken ?_
    change 0 + (0 + G.H.charge 1) + 0 ≤ _
    omega

/-- opcodeEqual replaces the two top items by the answer, or it returns an
error. -/
theorem equal_run
    (enter : GoEnter G.p G.H depth 48 here btcdRV64OpcodeEqual G.I G.start s)
    (needs : EqualNeeds G.p lib G.H d G.I G.start) (deep : 312 ≤ depth ∧ 120 + d ≤ depth)
    (thread : s.regs 27 = G.g) (at_ : s.regs 14 = G.vm) (read : Span G.p.readable G.vm 1)
    (owned : Owned G.p G.H ⟨s.regs 2, depth, 48⟩ G.I (G.vm + 288) G.main G.rows s.mem)
    (holds : Holds s.mem (G.vm + 288) G.main G.rows xs) (seen : ∀ x ∈ xs, x.At G.p G.I G.start)
    (enough : G.H.charge 24 ≤ fee ∧ G.H.charge 1 ≤ fee) (room : fee ≤ G.H.room s.mem)
    (data : List UInt8) :
    Served G.p lib (fun t => Back s t ∧
      Answer G s.mem (equalRule data (xs.map Item.bytes)) (t.regs 10) t.mem ∧
      GoSpent G.H (s.regs 2) (ranges (G.vm + 288) G.main G.rows ++ [(s.regs 2 + 8, 40)]) fee s.mem
        t.mem) s := by
  have code := needs.code
  have few := holds.room
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 120) enter
    (show 120 + (depth - 120) ≤ depth by omega) (by decide) owned holds
  rw [thread] at run b close
  refine .block (asks b.stage.kept code run rfl at_ read) fun u ⟨m, k, at1, r10, r11⟩ => ?_
  refine (b.turn k).nip at1 needs.stack (by omega) (by decide) r10 (i := 0) (by rw [r11]; decide)
    (by omega) (by simp [Segwit.Avoid, Layout.top]) (by decide)
    (fun t x ys eq run popped next => ?_) fun t eq run fault next => ?_
  · obtain rfl := StackMoves.nip_top eq
    refine .block (EqualOp.next next.stage.kept code run popped.ptr popped.size popped.fine.1)
      fun u ⟨m, k, at2, r10, r11⟩ => ?_
    refine (next.turn k).nip at2 needs.stack (by omega) (by decide) r10 (i := 0)
      (by rw [r11]; decide) (by omega) (by simp [Segwit.Avoid, Layout.top]) (by decide)
      (fun w y rest eq run' popped' next' => ?_) fun w eq run fault next => ?_
    · obtain rfl := StackMoves.nip_top eq
      have finish {v : State} (run : Runs (here + 108) (s.regs 2 - word layout.frame) G.g v)
          (answer : v.regs 10 = if y.bytes = x.bytes then 1 else 0)
          (b : OnMain G layout (ranges (G.vm + 288) G.main G.rows) (s.regs 2 - word layout.frame)
            (depth - 120) s.mem (saved x.ptr G.vm (s.regs 1) x.bytes.length) 0 rest v.mem) :
          Served G.p lib (fun t => Back s t ∧
            Answer G s.mem (equalRule data ((x :: y :: rest).map Item.bytes)) (t.regs 10) t.mem ∧
            GoSpent G.H (s.regs 2) (ranges (G.vm + 288) G.main G.rows ++ [(s.regs 2 + 8, 40)]) fee
              s.mem t.mem) v :=
        (answers (bit := decide (y.bytes = x.bytes)) b needs (by omega) enter.even
          (fun z mem => seen z (.tail _ (.tail _ mem))) run (by simpa using answer)
          (by simp only [List.length_cons] at few; omega) (by omega)).mono
          fun t ⟨run, out, stage⟩ =>
            have ⟨back, spent⟩ := close (stage.weaken enough.2) run
            ⟨back, out, spent⟩
      have frame := next'.stage.kept.frame
      have source {z : Item} (at_ : z.At G.p G.I G.start) :
          Span G.p.readable z.ptr z.bytes.length ∧ Stored z.ptr z.bytes w.mem :=
        ⟨at_.1.mono fun _ h => h.1,
          fun i lt => (frame.same _ (at_.1.2 i lt).2).trans (at_.2.1 i lt)⟩
      have ax := seen x (.head _)
      have ay := seen y (.tail _ (.head _))
      have shortX := ax.2.2.1
      have shortY := ay.2.2.1
      by_cases even : y.bytes.length = x.bytes.length
      · refine .block (EqualOp.compare next'.stage.kept code run' popped'.ptr
          (even ▸ popped'.size) popped'.fine.1) fun u ⟨at3, r10, r11, r12⟩ => ?_
        refine next'.stage.kept.compare at3 needs.equalJump needs.equal needs.flag (by decide)
          r10 r11 r12 (by omega) even (source ax).1 (source ay).1 (source ax).2 (source ay).2
          fun v run answer same => ?_
        rw [← same] at next'
        refine finish run (answer.trans ?_) next'
        by_cases same : y.bytes = x.bytes
        · rw [ite_eq_left same, ite_eq_left same.symm]
        rw [ite_eq_right same, ite_eq_right fun eq => same eq.symm]
      refine .block (EqualOp.differ next'.stage.kept code run' popped'.size popped'.fine.1
        fun eq => even ?_) fun v ⟨run, answer, same⟩ => ?_
      · exact (StackWords.word_inj (by omega) (by omega)).mp eq
      rw [← same] at next'
      exact finish run (answer.trans (ite_eq_right fun eq => even (congrArg _ eq)).symm) next'
    obtain rfl := StackMoves.nip_empty eq
    refine .block (refuses (next.stage.forget (by simp)).kept code enter.even run fault.ne_nil)
      fun v ⟨run, same, r10⟩ => .done ?_
    have last := next.stage
    rw [← same] at last
    have ⟨back, spent⟩ := close (last.weaken (more := fee) (by omega)) run
    exact ⟨back, show v.regs 10 ≠ 0 by rw [r10]; exact fault.ne_nil, spent⟩
  obtain rfl := StackMoves.nip_empty eq
  refine .block (fails (next.stage.forget (by simp)).kept code enter.even run fault.ne_nil)
    fun v ⟨run, same, r10⟩ => .done ?_
  have last := next.stage
  rw [← same] at last
  have ⟨back, spent⟩ := close (last.weaken (more := fee) (by omega)) run
  exact ⟨back, show v.regs 10 ≠ 0 by rw [r10]; exact fault.ne_nil, spent⟩

end EqualOp

end BtcLean.Impl.ISA.RV64.Method
