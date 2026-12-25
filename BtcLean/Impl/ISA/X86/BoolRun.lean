import BtcLean.Impl.ISA.LoopKept
import BtcLean.Impl.ISA.X86.BoolBlocks

/-!
  # btcd's PopBool on x86-64

  PopBool removes the top item from a stack and reads it as a Boolean value.
  OP_IF, OP_NOTIF, OP_VERIFY and the check at the end of a script use it.

  Checked claims:
  * On a stack with an item, PopBool returns the value of the Script rule and
    leaves the other items.
  * On an empty stack it returns a script error for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.X86.PopBool

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link ptr : Word}
  {depth slots cost d n i : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {s : State} {bytes : List UInt8} {x : Item}

/-- What PopBool returns: the value of the top item, or an error. The other
items stay on the stack. -/
def Outcome (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots : Nat) (m : Memory)
    (t : State) : List Item → Prop
  | x :: ys => t.regs 0 = (if castToBool x.bytes then 1 else 0) ∧ t.regs 3 = 0 ∧
      Holds t.mem stk main slots ys ∧
      GoEffect p writerAssert H sp (ranges stk main slots ++ [(sp + 8, 8)]) 0 m t.mem
  | [] => StackFault p H (t.regs 3) (t.regs 1) m t.mem ∧
      GoEffect p writerAssert H sp (ranges stk main slots ++ [(sp + 8, 8)]) (H.charge 24) m t.mem

/-- The scan of the bytes of an item from the index `i`. -/
theorem scan (b : Stage p H layout rs sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 48) sp g s) (at_ : s.regs 0 = ptr)
    (size : s.regs 3 = word n) (index : s.regs 1 = word i) (small : n < 2 ^ 63)
    (more : i + bytes.length = n) (read : Span p.readable ptr n)
    (view : ∀ k (h : k < bytes.length), s.mem (ptr + word (i + k)) = bytes[k].toBitVec) :
    Served p lib (fun u => Runs link (sp + word 32) g u ∧ u.mem = s.mem ∧
      u.regs 0 = (if castToBool bytes then 1 else 0) ∧ u.regs 3 = 0) s := by
  induction bytes generalizing i s with
  | nil =>
    obtain rfl : i = n := by simpa using more
    exact .block (ends b code user canonical run size index) fun u h => .done h
  | cons b' bytes ih =>
    refine .block (looks b code user canonical run at_ size index small more read
      (view 0 (by simp))) fun u ⟨same, way⟩ => ?_
    rcases way with ⟨rfl, run, r0, r3, r1⟩ | ⟨-, run, r0, r3⟩
    · rw [Script.castToBool_zero_cons, ← same]
      refine ih (by rw [same]; exact b) run r0 r3 r1 (by simp at more; omega) fun k h => ?_
      rw [same, show i + 1 + k = i + (k + 1) by omega]
      exact view (k + 1) (by simpa using h)
    exact .done ⟨run, same, r0, r3⟩

/-- PopBool removes the top item and returns its Boolean value, or it returns an
error. -/
theorem bool_run (enter : GoEnter p H depth 16 here btcdAMD64PopBool I start s)
    (code : Linked p I start (here, btcdAMD64PopBool)) (needs : StackNeeds p lib H d I start)
    (deep : 176 + d ≤ depth ∧ 240 ≤ depth) (at_ : s.regs 0 = stk)
    (owned : Owned p H ⟨s.regs 4, depth, 16⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (seen : ∀ x ∈ xs, x.At p I start)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Outcome p H (s.regs 4) stk main slots s.mem t xs) s := by
  have user := needs.slices.user
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 24) enter
    (show 24 + (depth - 24) ≤ depth by omega) (by decide) owned holds
  refine .block (opens b code user (by omega) run at_) fun u ⟨m, b, at_, r0, r3⟩ => ?_
  refine b.nip at_ needs (by omega) (by decide) r0 r3 (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  · obtain rfl := StackMoves.nip_top eq
    have ⟨span, view, short, _⟩ := seen x (.head _)
    refine .block (starts next.stage code run popped.fine.1) fun u ⟨run, same, r0, r3, r1⟩ => ?_
    have b1 := next.stage
    rw [← same] at b1
    refine (scan (bytes := x.bytes) b1 code user enter.canonical run (r0.trans popped.ptr)
      (r3.trans popped.size) r1 (by omega) (by omega) (span.mono fun _ h => h.1)
      fun k h => ?_).mono fun v ⟨run, same', r0, r3⟩ => ?_
    · rw [Nat.zero_add, b1.kept.frame.same _ (span.2 k h).2]
      exact view k h
    have b2 := b1
    rw [← same'] at b2
    have ⟨back, e⟩ := close b2 run
    exact ⟨back, r0, r3, by rw [same', same]; exact next.holds, e⟩
  obtain rfl := StackMoves.nip_empty eq
  refine .block (fails next.stage code user enter.canonical run fault.ne_nil)
    fun v ⟨run, same, r3, r1⟩ => .done ?_
  have b1 := next.stage
  rw [← same] at b1 fault
  have ⟨back, e⟩ := close b1 run
  exact ⟨back, by rw [r3, r1]; exact fault, by simpa using e⟩

end BtcLean.Impl.ISA.X86.PopBool
