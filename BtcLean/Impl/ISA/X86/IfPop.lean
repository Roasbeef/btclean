import BtcLean.Impl.ISA.X86.BoolRun
import BtcLean.Impl.ISA.X86.IfPopCode

/-!
  # btcd's popIfBool on x86-64

  OP_IF and OP_NOTIF take their argument off the main stack with popIfBool. The
  engine marks a tapscript with its witness program and the version 1.

  Checked claims:
  * On a stack with an item, popIfBool returns the value of the Script rule and
    leaves the other items.
  * It returns an error on an empty stack and, in a tapscript, for every
    argument that is not empty and not the byte 1.
-/

namespace BtcLean.Impl.ISA.X86.IfPop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.Loop (IfMarks IfWide)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- What popIfBool returns: the value of the top item, or an error. The other
items stay on the stack. -/
def Outcome (stk main : Word) (slots : Nat) (strict : Bool) (t : State) : List Item → Prop
  | [] => t.regs 3 ≠ 0
  | x :: ys => (IfWide strict x.bytes ∧ t.regs 3 ≠ 0) ∨
      (¬IfWide strict x.bytes ∧ t.regs 0 = (if castToBool x.bytes then 1 else 0) ∧
        t.regs 3 = 0 ∧ Holds t.mem stk main slots ys)

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm stk main : Word}
  {depth slots d : Nat} {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}
  {strict : Bool}

/-- popIfBool takes the argument of a conditional off the main stack. -/
theorem if_run (enter : GoEnter p H depth 16 here btcdAMD64PopIfBool I start s)
    (code : Linked p I start (here, btcdAMD64PopIfBool))
    (pop : Linked p I start (btcdAMD64PopBoolBase, btcdAMD64PopBool))
    (needs : StackNeeds p lib H d I start) (deep : 232 + d ≤ depth ∧ 296 ≤ depth)
    (at_ : s.regs 0 = vm) (main_ : vm + 288 = stk)
    (flags : Source p H ⟨s.regs 4, depth, 16⟩ s.mem vm 4)
    (fields : Source p H ⟨s.regs 4, depth, 16⟩ s.mem (vm + 384) 16)
    (marks : IfMarks vm s.mem strict)
    (owned : Owned p H ⟨s.regs 4, depth, 16⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (seen : ∀ x ∈ xs, x.At p I start)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Outcome stk main slots strict t xs ∧
      GoEffect p writerAssert H (s.regs 4) (ranges stk main slots ++ [(s.regs 4 + 8, 8)])
        (H.charge 24) s.mem t.mem) s := by
  have user := needs.slices.user
  have canonical := enter.canonical
  have inner {b : Word} {n : Nat} (h : Source p H ⟨s.regs 4, depth, 16⟩ s.mem b n) :
      Source p H ⟨s.regs 4 - word 48, depth - 48, layout.top⟩ s.mem b n :=
    h.callee (k := 48) enter.frame.held (by dsimp only; omega)
      (show 48 + 8 + 8 ≤ 48 + 16 by decide)
  obtain ⟨sp, eq, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 48) enter
    (show 48 + (depth - 48) ≤ depth by omega) (by decide) owned holds
  have some' : 8 ≤ depth - 48 := by omega
  change s.regs 4 - word 48 = sp at eq
  rw [eq] at inner
  refine .block (opens b.stage code user some' run at_ (inner flags) (inner fields) marks)
    fun u ⟨m, k, r0, way⟩ => ?_
  have b1 := b.turn k
  have hidden {base ret : Word} (at1 : Enters base ret sp (s.regs 14) m u) :
      H.Grown 0 s.mem u.mem := by
    simpa using b1.stage.effect.grown.trans (at1.hidden b1.stage.kept.frame some').grown
  cases strict with
  | false =>
    rw [ite_eq_right (by decide)] at way
    have ⟨owned1, holds1⟩ := b1.object way (d := depth - 56) (top := 16) (by omega) (by decide)
    refine (PopBool.bool_run (way.enter b1.stage.kept.frame pop (d := depth - 56)
      (by omega) (by decide) (by decide)) pop needs (by omega) (r0.trans main_) owned1
      holds1 seen (by have := (hidden way).room; omega)).bind fun t ⟨back, out⟩ => ?_
    have run1 := way.back back
    cases xs with
    | nil =>
      have ⟨fault, e⟩ := out
      have b2 := (b1.visit (ys := []) way some' e (of_decide_eq_true rfl) (by decide)).1
      refine Served.block (hands b2 code user canonical run1)
        fun u ⟨run2, same, _, u3, _⟩ => .done ?_
      rw [← same] at b2
      have ⟨back, e⟩ := close (b2.weaken (more := H.charge 24) (by omega)) run2
      exact ⟨back, by rw [Outcome, u3]; exact fault.ne_nil, e⟩
    | cons x ys =>
      have ⟨r0, r3, holds2, e⟩ := out
      have b2 := (b1.visit way some' e (of_decide_eq_true rfl) (by decide)).2 holds2
      refine Served.block (hands b2.stage code user canonical run1)
        fun u ⟨run2, same, u0, u3, _⟩ => .done ?_
      rw [← same] at b2
      have ⟨back, e⟩ := close (b2.stage.weaken (more := H.charge 24) (Nat.zero_le _)) run2
      exact ⟨back, .inr ⟨fun no => Bool.noConfusion no.1, u0.trans r0, u3.trans r3, b2.holds⟩, e⟩
  | true =>
    rw [ite_eq_left rfl] at way
    refine b1.nip way.1 needs (by omega) (by decide) (r0.trans main_) way.2 (by omega)
      (of_decide_eq_true rfl) (by decide) (fun t x ys split run1 popped b2 => ?_)
      fun t split run1 fault b2 => ?_
    · obtain rfl := StackMoves.nip_top split
      have ⟨span, view, short, _⟩ := seen x (.head _)
      have byte (lt : 0 < x.bytes.length) : UserSpan p.readable x.ptr 1 ∧
          readLE t.mem x.ptr 1 = (x.bytes[0]'lt).toBitVec.zeroExtend 64 := by
        have first := view 0 lt
        rw [show x.ptr + word 0 = x.ptr from BitVec.add_zero _] at first
        have at0 := (b2.stage.kept.frame.same _ (by
          simpa [word] using (span.2 0 lt).2)).trans first
        exact ⟨user.read (by simpa using (span.mono fun _ h => h.1).field 0 1 (by omega)),
          by rw [readByte, at0]⟩
      by_cases bad : IfWide true x.bytes
      · refine Served.block (rejects b2.stage code user some' run1 popped.fine.1 popped.ptr
          popped.size (by omega) ?_) fun v ⟨m2, next, a, c, which, k2, at2, v0, v3⟩ => ?_
        · obtain ⟨_, some, one⟩ := bad
          rcases Nat.lt_or_ge 1 x.bytes.length with more | few
          · exact .inl more
          have lt : 0 < x.bytes.length := List.length_pos_iff.mpr some
          have single : x.bytes.length = 1 := by omega
          refine .inr ⟨single, (byte lt).1, _, (byte lt).2, fun same => one ?_⟩
          obtain ⟨b, is⟩ := List.length_eq_one_iff.mp single
          simp only [is, List.getElem_cons_zero] at same ⊢
          rw [same]
        have left := b2.stage.effect.grown.room
        have error : Spend.ErrorAt m2 (sp + word 16) (word 58) a c :=
          ⟨known% k2 16 8 (word 58), by rw [BitVec.add_assoc]; exact known% k2 24 8 a,
            by rw [BitVec.add_assoc]; exact known% k2 32 8 c⟩
        refine k2.box needs.boxes at2 needs.box (by omega)
          (by rcases which with rfl | rfl <;> decide) needs.type v0 v3 (by decide) (by decide)
          error (by omega) (of_decide_eq_true rfl) (by decide) fun y run3 k3 new => ?_
        have b3 := b2.stage.turn k3
        refine Served.block (fails which b3 (by field_mem) code user canonical run3)
          fun z ⟨run4, same, z3, _⟩ => .done ?_
        rw [← same] at b3
        have ⟨back, e⟩ := close (b3.weaken (more := H.charge 24) (by omega)) run4
        exact ⟨back, .inl ⟨bad, by rw [z3]; decide⟩, e⟩
      have small : x.bytes = [] ∨ x.bytes = [1] := by
        by_contra! no
        exact bad ⟨rfl, no⟩
      refine Served.block (minimal b2.stage code user canonical run1 popped.fine.1 popped.ptr
        popped.size (small.imp_right fun one => ⟨one, ?_⟩)) fun u ⟨run2, same, u0, u3⟩ => .done ?_
      · have lt : 0 < x.bytes.length := by rw [one]; decide
        refine ⟨(byte lt).1, (byte lt).2.trans ?_⟩
        simp only [one]
        rfl
      rw [← same] at b2
      have ⟨back, e⟩ := close (b2.stage.weaken (more := H.charge 24) (Nat.zero_le _)) run2
      exact ⟨back, .inr ⟨bad, u0, u3, b2.holds⟩, e⟩
    obtain rfl := StackMoves.nip_empty split
    refine Served.block (refuses b2.stage code user canonical run1 fault.ne_nil)
      fun u ⟨run2, same, u3, _⟩ => .done ?_
    rw [← same] at b2
    have ⟨back, e⟩ := close (b2.stage.weaken (more := H.charge 24) (by omega)) run2
    exact ⟨back, by rw [Outcome, u3]; exact fault.ne_nil, e⟩

end BtcLean.Impl.ISA.X86.IfPop
