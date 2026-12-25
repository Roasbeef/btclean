import BtcLean.Impl.ISA.X86.AbstractNamed
import BtcLean.Impl.ISA.X86.AbstractNeeds
import BtcLean.Impl.ISA.X86.BoolRun
import BtcLean.Impl.ISA.X86.PayToHashAbstract

/-!
  # btcd's abstractVerify on x86-64

  OP_VERIFY and the opcodes that end in a check call abstractVerify. It pops a
  Boolean value. If the value is false, it returns a script error with the code
  that its caller chose.

  Checked claims:
  * For every record of an opcode and every error code, a run returns nil if and
    only if the stack has a true item on top. Then the other items are left.
  * A false item gives a new script error with the code of the caller, and an
    empty stack gives one for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.X86.AbstractVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (concat_call)
open BtcLean.Impl.ISA.X86.PayToHash.Abstract (here layout saved)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link op err : Word}
  {depth slots cost d fee : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {s : State}

/-- What abstractVerify returns for the items of the stack and the error code
`err`. -/
def Outcome (p : Permissions) (H : GoHeap) (stk main err : Word) (slots : Nat) (m : Memory)
    (t : State) : List Item → Prop
  | x :: ys => if castToBool x.bytes then
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ Holds t.mem stk main slots ys else
      t.regs 0 = btcdAMD64ErrorITabBase ∧ ∃ ptr len, NewError p H (t.regs 3) err ptr len m t.mem
  | [] => StackFault p H (t.regs 0) (t.regs 3) m t.mem

/-- The method returns the error of PopBool. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first (saved op err link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64AbstractVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 42) sp g s) (bad : s.regs 3 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 80) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 3 ∧ u.regs 3 = s.regs 1 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 72 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 64 8 (by decide), k.get user 72 8 (by decide),
    by rwa [show readLE s.mem (sp + 72#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- abstractVerify pops a Boolean value and returns an error unless it is
true. -/
theorem verify_run (enter : GoEnter p H depth 32 here btcdAMD64AbstractVerify I start s)
    (needs : VerifyNeeds p lib H d I start) (named : Named p I start (s.regs 0))
    (deep : 256 + d ≤ depth ∧ 320 ≤ depth) (at_ : s.regs 3 + 288 = stk)
    (engine : Span p.readable (s.regs 3) 1)
    (owned : Owned p H ⟨s.regs 4, depth, 32⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (seen : ∀ x ∈ xs, x.At p I start)
    (enough : H.charge ((readLE start (s.regs 0 + 16) 8).toNat + 7) + H.charge 24 ≤ fee)
    (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Outcome p H stk main (s.regs 1) slots s.mem t xs ∧
      GoEffect p writerAssert H (s.regs 4) (ranges stk main slots ++ [(s.regs 4 + 8, 24)]) fee
        s.mem t.mem) s := by
  have user := needs.stack.slices.user
  have code := needs.code
  have canonical := enter.canonical
  change H.charge ((readLE start (s.regs 0 + 16#64) 8).toNat + 7) + _ ≤ fee at enough
  obtain ⟨sp, down, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 72) enter
    (show 72 + (depth - 72) ≤ depth by omega) (by decide) owned holds
  have some' : 8 ≤ depth - 72 := by omega
  refine .block (PayToHash.Abstract.enter b.stage.kept code user some' run rfl rfl rfl
    (user.read engine)) fun u ⟨m, k, at1, r0⟩ => ?_
  have b1 := b.turn k
  have hidden := at1.hidden b1.stage.kept.frame some'
  have ⟨owned1, holds1⟩ := b1.object at1 (d := depth - 80) (top := 16) (by omega) (by decide)
  refine (PopBool.bool_run (at1.enter b1.stage.kept.frame needs.pop (d := depth - 80)
    (by omega) (by decide) (by decide)) needs.pop needs.stack (by omega) (r0.trans at_) owned1
    holds1 seen (by
      have := b1.stage.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, out⟩ => ?_
  have run1 := at1.back back
  cases xs with
  | nil =>
    have ⟨fault, e⟩ := out
    have b2 := (b1.visit (ys := []) at1 some' e (of_decide_eq_true rfl) (by decide)).1
    refine Served.block (refuses b2 code user canonical run1 fault.ne_nil)
      fun u ⟨run2, same, u0, u3⟩ => .done ?_
    have fault := fault.before (b1.stage.effect.grown.trans hidden.grown)
    rw [← same] at b2 fault
    have ⟨back, e⟩ := close (b2.weaken (more := fee) (by omega)) run2
    exact ⟨back, by rw [Outcome, u0, u3]; exact fault, e⟩
  | cons x ys =>
    have ⟨r0, r3, holds2, e⟩ := out
    have b2 := (b1.visit at1 some' e (of_decide_eq_true rfl) (by decide)).2 holds2
    by_cases value : castToBool x.bytes
    · rw [ite_eq_left value] at r0
      refine Served.block (PayToHash.Abstract.pass b2.stage.kept code user canonical run1
        (by rw [r0]; rfl) r3) fun u ⟨run2, u0, u3, same⟩ => .done ?_
      rw [← same] at b2
      have ⟨back, e⟩ := close (b2.stage.weaken (more := fee) (Nat.zero_le _)) run2
      exact ⟨back, by rw [Outcome, ite_eq_left value]; exact ⟨u0, u3, b2.holds⟩, e⟩
    rw [ite_eq_right value] at r0
    have now (off : Nat) (le : off + 8 ≤ 32) :=
      b2.stage.kept.frame.read (named.fixed.field off 8 le)
    have access (off : Nat) (le : off + 8 ≤ 32) := user.read (named.read.field off 8 le)
    have left := b2.stage.effect.grown.room
    refine Served.block (PayToHash.Abstract.message b2.stage.kept code user some' run1
      (by rw [r0]; rfl) r3 ⟨access 8 (by decide), now 8 (by decide)⟩
      ⟨access 16 (by decide), now 16 (by decide)⟩) fun u ⟨at2, u0, u3, u1, u7, u6⟩ => ?_
    refine concat_call needs.joins b2.stage.kept at2 needs.join (by omega) (by decide) u0 u3
      (congrArg _ u1) u7 (show _ = 7 by rw [u6]; rfl) named.name needs.suffix
      (by omega) (of_decide_eq_true rfl) (by decide) fun v run2 k1 => ?_
    refine Served.block (PayToHash.Abstract.fill k1 code user some' run2 rfl rfl)
      fun w ⟨m1, k2, at3, w0, w3⟩ => ?_
    have error : Spend.ErrorAt m1 (sp + word 40) (s.regs 1) (v.regs 0) (v.regs 3) :=
      ⟨known% k2 40 8 (s.regs 1), by rw [BitVec.add_assoc]; exact known% k2 48 8 (v.regs 0),
        by rw [BitVec.add_assoc]; exact known% k2 56 8 (v.regs 3)⟩
    refine k2.box needs.stack.boxes at3 needs.stack.box (by omega) (by decide) needs.stack.type w0
      w3 (by decide) (by decide) error (by omega) (of_decide_eq_true rfl) (by decide)
      fun x' run3 k3 new => ?_
    refine Served.block (PayToHash.Abstract.fail k3 (by field_mem) code user canonical run3)
      fun y ⟨run4, y0, y3, same⟩ => .done ?_
    have b3 := b2.stage.turn k3
    have new := new.before b2.stage.effect.grown
    rw [← same] at b3 new
    have ⟨back, e⟩ := close (b3.weaken (more := fee) (by omega)) run4
    exact ⟨back, by rw [Outcome, ite_eq_right value, y3]; exact ⟨y0, _, _, new⟩, e⟩

end BtcLean.Impl.ISA.X86.AbstractVerify
