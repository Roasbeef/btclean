import BtcLean.Impl.ISA.RV64.MethodCall

/-!
  # The methods of a btcd script stack on RV64

  Methods such as DropN and RotN change the stack and return an error. This
  module states their result, and it connects the frame of a method with the
  state that its caller sees.

  Checked claims:
  * A method that ends inside its frame meets the contract for its caller.
  * The caller of a method keeps its frame, and it goes on with the new items or
    with a script error.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A method at its return. It has `n` bytes of argument slots. -/
def MethodOutcome (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots n : Nat) (m : Memory)
    (t : State) : Option (List Item) → Prop
  | some ys => t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ Holds t.mem stk main slots ys ∧
      GoSpent H sp (ranges stk main slots ++ [(sp + 8, n)]) 0 m t.mem
  | none => StackFault p H (t.regs 10) (t.regs 11) m t.mem ∧
      GoSpent H sp (ranges stk main slots ++ [(sp + 8, n)]) (H.charge 24) m t.mem

/-- The same in terms of the frame of the method. -/
def MethodEnd (p : Permissions) (H : GoHeap) (L : Layout) (sp g link : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (stk main : Word) (slots : Nat) (t : State)
    (r : Option (List Item)) : Prop :=
  Runs link (sp + word L.frame) g t ∧ match r with
    | some ys => t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
        StackStage p H L (ranges stk main slots) sp g depth I start first stk main slots [] 0 ys
          t.mem
    | none => StackFault p H (t.regs 10) (t.regs 11) first t.mem ∧
        Stage p H L (ranges stk main slots) sp g depth I start first [] (H.charge 24) t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main base ret link : Word} {depth d slots cost n : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {xs : List Item} {code : Array (BitVec 8)}
  {r : Option (List Item)} {s u : State} {post : State → Prop}

/-- A proof about the frame of a method gives the contract of the method. -/
theorem method_run (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0)
    (owned : Owned p H ⟨s.regs 2, depth, 8 + L.args⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs)
    (run : ∀ sp, Runs base (sp + word L.frame) (s.regs 27) s →
      StackStage p H L (ranges stk main slots) sp (s.regs 27) d I start s.mem stk main slots
        [] 0 xs s.mem →
      Served p lib (fun t => MethodEnd p H L sp (s.regs 27) (s.regs 1) d I start
        s.mem stk main slots t r) s) :
    Served p lib (fun t => Back s t ∧
      MethodOutcome p H (s.regs 2) stk main slots L.args s.mem t r) s := by
  obtain ⟨sp, rfl, at_, b, close⟩ := StackStage.place e deep even owned holds
  refine (run _ at_ b).mono fun t ⟨back, out⟩ => ?_
  cases r with
  | none =>
    have ⟨fault, b⟩ := out
    have ⟨back, e⟩ := close b back
    exact ⟨back, fault, e⟩
  | some ys =>
    have ⟨r0, r3, b⟩ := out
    have ⟨back, e⟩ := close b.stage back
    exact ⟨back, r0, r3, b.holds, e⟩

/-- A routine calls a method and continues in both cases. -/
theorem StackStage.method
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters base ret sp g m u) (avoid : Avoid l [(8, n)] L.top)
    (fits : 8 + n ≤ L.frame)
    (run : Served p lib (fun t => Back u t ∧
      MethodOutcome p H (u.regs 2) stk main slots n u.mem t r) u)
    (good : ∀ t ys, r = some ys → Runs ret sp g t → t.regs 10 = 0 → t.regs 11 = 0 →
      StackStage p H L rs sp g depth I start first stk main slots l cost ys t.mem →
      Served p lib post t)
    (bad : ∀ t, r = none → Runs ret sp g t →
      StackFault p H (t.regs 10) (t.regs 11) first t.mem →
      Stage p H L rs sp g depth I start first l (cost + H.charge 24) t.mem → Served p lib post t) :
    Served p lib post u := by
  refine run.bind fun t ⟨back, out⟩ => ?_
  cases r with
  | none =>
    have ⟨fault, e⟩ := out
    exact bad t rfl (at_.back back) (fault.before (at_.mem ▸ b.stage.effect.grown))
      (b.visit (ys := []) at_ e avoid fits).1
  | some ys =>
    have ⟨r0, r3, holds, e⟩ := out
    exact good t ys rfl (at_.back back) r0 r3 ((b.visit at_ e avoid fits).2 holds)

end BtcLean.Impl.ISA.RV64.Method
