import BtcLean.Impl.ISA.LoopEqual
import BtcLean.Impl.ISA.X86.EqualBlocks
import BtcLean.Impl.ISA.X86.EqualNeeds
import BtcLean.Impl.ISA.X86.NewItem
import BtcLean.Impl.ISA.X86.StackCall

/-!
  # OP_EQUAL in btcd on x86-64

  The function pops two items, compares their lengths and then their bytes, and
  pushes the answer. A true answer is a new byte one, and a false answer is an
  item without bytes.

  Checked claims:
  * On every stack with two items the function replaces them by the answer and
    returns nil.
  * On a shorter stack it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.EqualOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash.Equal (here layout saved)
open BtcLean.Script.Interpreter (encodeBool)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link ptr : Word}
  {depth d slots cost len fee : Nat} {I : Word → Prop} {start first : Memory}
  {rs : List (Word × Nat)} {xs : List Item} {s : State}

/-- What the function leaves for the items of the stack. -/
def Outcome (p : Permissions) (H : GoHeap) (stk main : Word) (slots : Nat) (m : Memory)
    (t : State) : List Item → Prop
  | x :: y :: rest => t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      PushOutcome p H stk main slots rest (encodeBool (decide (y.bytes = x.bytes))) m t.mem
  | _ => t.regs 0 ≠ 0

/-- The function knows the answer and pushes it. -/
theorem answers {bit : Bool}
    (b : StackStage p H layout (ranges (vm + 288) main slots) sp g depth I start first (vm + 288)
      main slots (saved ptr vm link len) 0 xs s.mem)
    (needs : EqualNeeds p lib H d I start) (deep : 8 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 118) sp g s)
    (answer : (s.regs 0).truncate 8 = if bit then 1#8 else 0#8) (free : xs.length < slots)
    (room : H.charge 1 ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 120) g t ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      Stage p H layout (ranges (vm + 288) main slots) sp g depth I start first
        (saved ptr vm link len) (H.charge 1) t.mem ∧
      PushOutcome p H (vm + 288) main slots xs (encodeBool bit) first t.mem) s := by
  have code := needs.code
  have user := needs.stack.slices.user
  have quiet := needs.stack.slices.quiet
  cases bit with
  | false =>
    refine .block (PayToHash.Equal.falsity b.stage.kept code run answer)
      fun t ⟨run, r0, r1, same⟩ => ?_
    rw [← same] at b
    refine .block (pushes (x := ⟨0, 0, []⟩) b code user quiet canonical run r1 r0 r0 free)
      fun u ⟨run, r0, r3, last⟩ => .done ⟨run, r0, r3, last.stage.weaken (Nat.zero_le _),
        ⟨0, 0, []⟩, rfl, .empty _ _, last.holds⟩
  | true =>
    refine .block (PayToHash.Equal.truth b.stage.kept code user (by omega) run answer)
      fun t ⟨at_, r0⟩ => ?_
    have grown := b.stage.effect.grown
    refine b.stage.kept.make needs.makes at_ needs.make deep (by decide) needs.type r0
      (by have := grown.room; change 0 + H.charge 1 ≤ _; omega) (of_decide_eq_true rfl) (by decide)
      fun u run k own fresh => ?_
    refine .block (PayToHash.Equal.mark k code user run own fresh.toNew)
      fun v ⟨run, r0, r1, stored, own, k⟩ => ?_
    have c := b.turn k
    have new : NewItem p H ⟨u.regs 0, 1, [1]⟩ s.mem v.mem :=
      .buffer own fresh.free stored (by simp) le_rfl (by decide)
    refine .block (pushes (x := ⟨u.regs 0, 1, [1]⟩) c.rebase code user quiet canonical run r1 r0 r0
      free) fun w ⟨run, r0, r3, last⟩ => .done ⟨run, r0, r3, ?_, ⟨u.regs 0, 1, [1]⟩, rfl, ?_,
        last.holds⟩
    · refine (c.stage.join last.stage).weaken ?_
      change 0 + (0 + H.charge 1) + 0 ≤ _
      omega
    obtain ⟨J, fresh, at_⟩ := new.after b.rebase last.stage.effect
    exact ⟨J, fun y mine => ⟨(fresh y mine).1, fun old => (fresh y mine).2 (grown.live y old)⟩, at_⟩

/-- opcodeEqual replaces the two top items by the answer, or it returns an
error. -/
theorem equal_run (enter : GoEnter p H depth 48 here btcdAMD64OpcodeEqual I start s)
    (needs : EqualNeeds p lib H d I start) (deep : 264 + d ≤ depth ∧ 328 ≤ depth)
    (at_ : s.regs 6 = vm) (read : Span p.readable vm 1)
    (owned : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) main slots s.mem)
    (holds : Holds s.mem (vm + 288) main slots xs) (seen : ∀ x ∈ xs, x.At p I start)
    (enough : H.charge 24 ≤ fee ∧ H.charge 1 ≤ fee) (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Outcome p H (vm + 288) main slots s.mem t xs ∧
      GoEffect p writerAssert H (s.regs 4) (ranges (vm + 288) main slots ++ [(s.regs 4 + 8, 40)])
        fee s.mem t.mem) s := by
  have code := needs.code
  have user := needs.stack.slices.user
  have canonical := enter.canonical
  have few := holds.room
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 112) enter
    (show 112 + (depth - 112) ≤ depth by omega) (by decide) owned holds
  refine .block (PayToHash.Equal.enter b.stage.kept code user (by omega) run at_ (user.read read))
    fun u ⟨m, k, at1, r0, r3⟩ => ?_
  refine (b.turn k).nip at1 needs.stack (by omega) (by decide) r0 (i := 0) (by rw [r3]; decide)
    (by omega) (of_decide_eq_true rfl) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  · obtain rfl := StackMoves.nip_top eq
    refine .block (PayToHash.Equal.next next.stage.kept code user (by omega) run popped.ptr
      popped.size popped.fine.1)
      fun u ⟨m, k, at2, r0, r3⟩ => ?_
    refine (next.turn k).nip at2 needs.stack (by omega) (by decide) r0 (i := 0)
      (by rw [r3]; decide) (by omega) (of_decide_eq_true rfl) (by decide)
      (fun w y rest eq run' popped' next' => ?_) fun w eq run fault next => ?_
    · obtain rfl := StackMoves.nip_top eq
      have finish {v : State} (run : Runs (here + 118) (s.regs 4 - word layout.frame) (s.regs 14) v)
          (answer : (v.regs 0).truncate 8 = if y.bytes = x.bytes then 1#8 else 0#8)
          (b : StackStage p H layout (ranges (vm + 288) main slots) (s.regs 4 - word layout.frame)
            (s.regs 14) (depth - 112) I start s.mem (vm + 288) main slots
            (saved x.ptr vm (readLE s.mem (s.regs 4) 8) x.bytes.length) 0 rest v.mem) :
          Served p lib (fun t => Back s t ∧
            Outcome p H (vm + 288) main slots s.mem t (x :: y :: rest) ∧
            GoEffect p writerAssert H (s.regs 4)
              (ranges (vm + 288) main slots ++ [(s.regs 4 + 8, 40)]) fee s.mem t.mem) v :=
        (answers (bit := decide (y.bytes = x.bytes)) b needs (by omega) canonical run
          (by simpa using answer) (by simp only [List.length_cons] at few; omega)
          (by omega)).mono fun t ⟨run, r0, r3, stage, out⟩ =>
            have ⟨back, spent⟩ := close (stage.weaken (more := fee) enough.2) run
            ⟨back, ⟨r0, r3, out⟩, spent⟩
      have frame := next'.stage.kept.frame
      have source {z : Item} (at_ : z.At p I start) :
          Source p H ⟨s.regs 4 - word layout.frame, depth - 112, layout.top⟩ w.mem z.ptr
            z.bytes.length ∧ Stored z.ptr z.bytes w.mem :=
        ⟨.input frame (at_.1.mono fun _ h => h.1) (at_.1.mono fun _ h => h.2),
          fun i lt => (frame.same _ (at_.1.2 i lt).2).trans (at_.2.1 i lt)⟩
      have ax := seen x (.head _)
      have ay := seen y (.tail _ (.head _))
      have shortX := ax.2.2.1
      have shortY := ay.2.2.1
      by_cases even : y.bytes.length = x.bytes.length
      · refine .block (PayToHash.Equal.compare next'.stage.kept code user (by omega) run'
          popped'.ptr (even ▸ popped'.size) popped'.fine.1) fun u ⟨at3, r0, r3, r1⟩ => ?_
        refine next'.stage.kept.compare needs.compares at3 needs.equal needs.body (by omega)
          (by decide) r0 r3 r1 (by omega) even (source ax).1 (source ay).1 (source ax).2
          (source ay).2 fun v run answer k => ?_
        refine finish run (answer.trans ?_) (next'.turn k)
        by_cases same : y.bytes = x.bytes
        · rw [ite_eq_left same, ite_eq_left same.symm]
          rfl
        rw [ite_eq_right same, ite_eq_right fun eq => same eq.symm]
        rfl
      refine .block (PayToHash.Equal.differ next'.stage.kept code user run' popped'.size
        popped'.fine.1 fun eq => even ?_) fun v ⟨run, answer, same⟩ => ?_
      · exact (StackWords.word_inj (by omega) (by omega)).mp eq
      rw [← same] at next'
      exact finish run (answer.trans (ite_eq_right fun eq => even (congrArg _ eq)).symm) next'
    obtain rfl := StackMoves.nip_empty eq
    refine .block (refuses (next.stage.forget (by simp)) code user canonical run fault.ne_nil)
      fun v ⟨run, same, r0, _⟩ => .done ?_
    have last := next.stage
    rw [← same] at last
    have ⟨back, spent⟩ := close (last.weaken (more := fee) (by omega)) run
    exact ⟨back, show v.regs 0 ≠ 0 by rw [r0]; exact fault.ne_nil, spent⟩
  obtain rfl := StackMoves.nip_empty eq
  refine .block (fails (next.stage.forget (by simp)) code user canonical run fault.ne_nil)
    fun v ⟨run, same, r0, _⟩ => .done ?_
  have last := next.stage
  rw [← same] at last
  have ⟨back, spent⟩ := close (last.weaken (more := fee) (by omega)) run
  exact ⟨back, show v.regs 0 ≠ 0 by rw [r0]; exact fault.ne_nil, spent⟩

end BtcLean.Impl.ISA.X86.EqualOp
