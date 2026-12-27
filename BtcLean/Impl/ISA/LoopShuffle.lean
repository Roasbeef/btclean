import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.StackMoves

/-!
  # The opcodes that rearrange btcd's main stack

  The dispatcher of btcd calls a method of the main stack for DROP, DUP, OVER,
  ROT, SWAP and their double forms, for NIP and for TUCK. A method keeps, moves
  or copies items and never makes new bytes.

  Checked claims:
  * The rule of these opcodes is a rule on the main stack.
  * A method that leaves the right items, or returns an error if there are none,
    meets the contract of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (Answer Items ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context Opcode ScriptError)
open BtcLean.Script.Interpreter (shuffle applyShuffle execute)

/-- The rule of an opcode that rearranges the main stack. -/
def shuffleRule (op : UInt8) : StackRule := fun _ stack =>
  (shuffle (Opcode.ofByte op) stack).elim (.error .invalidStackOperation) .ok

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {n cost : Nat} {items : List Item}
  {r : Option (List Item)} {op : UInt8}

/-- The opcodes that rearrange the main stack without a function of their own. -/
def shuffles : List UInt8 := [109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 123, 124, 125]

/-- Their rule in the interpreter is this rule. -/
theorem shuffle_rule (ctx : Context) (mem : op ∈ shuffles) : OnStack ctx op (shuffleRule op) := by
  have plain : (Opcode.ofByte op).isConditional = false ∧ ∀ data next st,
      execute ctx data next (Opcode.ofByte op) st = applyShuffle (Opcode.ofByte op) st := by
    simp only [shuffles, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, fun _ _ _ => rfl⟩
  refine ⟨plain.1, fun data next st => (plain.2 data next st).trans ?_⟩
  unfold applyShuffle shuffleRule
  cases shuffle (Opcode.ofByte op) st.stack <;> rfl

/-- A method ran with the engine at `vm`. It has `n` bytes of argument slots.
It left the items `r`, or returned an error if there are none. -/
def Shuffled (H : GoHeap) (sp vm main : Word) (rows n cost : Nat) (m : Memory) (err : Word)
    (heap : Memory) (r : Option (List Item)) : Prop :=
  GoSpent H sp (ranges (vm + 288) main rows ++ [(sp + 8, n)]) cost m heap ∧
    match r with
    | some ys => err = 0 ∧ ScriptStack.Holds heap (vm + 288) main rows ys
    | none => err ≠ 0

/-- A method that leaves some of the items of the main stack meets the contract
of the loop for a rule with the same result. -/
theorem Given.moved {out : Except ScriptError (List (List UInt8))} (g : Given j v m)
    (st : Items (ground j v m) items m)
    (same : out.toOption = r.map (List.map Item.bytes))
    (sub : ∀ ys, r = some ys → ∀ y ∈ ys, y ∈ items) (fits : n ≤ 40) (fee : cost ≤ j.fee)
    (run : Shuffled j.H v.a.sp j.pl.vm j.pl.main j.pl.rows n cost m err heap r) :
    StackAfter j v m out err heap := by
  have top := g.area.2
  have ⟨spent, done⟩ := run
  refine Answer.after (cost := cost) ?_ fee ?_
  · cases r with
    | none =>
      obtain ⟨e, rfl⟩ : ∃ e, out = .error e := by
        cases out with
        | error e => exact ⟨e, rfl⟩
        | ok _ => cases same
      exact done
    | some ys =>
      obtain rfl : out = .ok (ys.map Item.bytes) := by
        cases out with
        | error e => cases same
        | ok _ => exact congrArg _ (Option.some.inj same)
      have now := g.stage.moved st (sub ys rfl) done.2 spent (by omega)
      exact ⟨done.1, fun _ => False, ys, nofun, rfl, now.1, now.2.1, now.2.2.1, fun y mem =>
        item_kept (now.2.2.2 y mem) fun x mine => ⟨.inl mine, rfl⟩⟩
  refine spent.mono fun q mem => ?_
  rw [ranges, show j.pl.vm + 288 + 8 = j.pl.vm + 296 from BitVec.add_assoc ..] at mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, .tail _ (.head _), .refl _⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- A method that rearranges the items as the rule of the opcode says. -/
theorem Given.shuffled (g : Given j v m) (eq : v.st.stack = items.map Item.bytes)
    (st : Items (ground j v m) items m)
    (same : shuffle (Opcode.ofByte op) (items.map Item.bytes) = r.map (List.map Item.bytes))
    (sub : ∀ ys, r = some ys → ∀ y ∈ ys, y ∈ items) (fits : n ≤ 40) (fee : cost ≤ j.fee)
    (run : Shuffled j.H v.a.sp j.pl.vm j.pl.main j.pl.rows n cost m err heap r) :
    StackAfter j v m (shuffleRule op v.data.bytes v.st.stack) err heap := by
  refine g.moved st ?_ sub fits fee run
  rw [eq, shuffleRule, same]
  cases r <;> rfl

end BtcLean.Impl.ISA.Loop
