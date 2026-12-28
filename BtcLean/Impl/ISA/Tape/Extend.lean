import BtcLean.Impl.ISA.Tape.Word

/-!
  # More operations after those of a function

  The proof of a function can need a word that the machine code does not compute, such as a limb
  without its excess bits. Such operations can follow those of the function.

  Checked claims:
  * The results of the function do not change.
  * The first results do not depend on the others.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- Add operations. The last one comes first. -/
def Extract.extend (e : Extract) (more : List Operation) : Extract := ⟨more ++ e.ops, e.outs⟩

/-- The results are words of the function. -/
def Extract.ready (e : Extract) (n : Nat) : Bool := e.outs.all fun
  | .node i => Nat.blt i (n + e.ops.length)
  | .const _ => true

private theorem pick_append {F : Calls} {ws : List Word} {i : Nat} {x : Word}
    {rest : List Operation} : ∀ {more : List Operation}, pick (words F ws rest) i = some x →
      pick (words F ws (more ++ rest)) i = some x
  | [], h => h
  | _ :: _, h => pick_cons (pick_append h)

private theorem length {F : Calls} {ws : List Word} : ∀ {l : List Operation},
    (words F ws l).length = ws.length + l.length
  | [] => rfl
  | _ :: l => by
    rw [words, List.length_cons, List.length_cons, length, Nat.add_assoc]

/-- The function gives the same results. -/
theorem Extract.eval_extend {F : Calls} {e : Extract} {more : List Operation} {args : List Word}
    (h : e.ready args.length = true) : (e.extend more).eval F args = e.eval F args := by
  funext j
  cases at_ : e.outs[j]? with
  | none => rw [eval, eval, extend, at_]; rfl
  | some a =>
    rw [eval_of (e := e.extend more) at_, eval_of at_]
    cases a with
    | const c => rfl
    | node i =>
      have lt := List.all_eq_true.mp h _ (List.mem_of_getElem? at_)
      have lt : i < (words F args.reverse e.ops).length := by
        rw [length, List.length_reverse]
        exact Nat.blt_eq.mp lt
      have found : pick (words F args.reverse e.ops) i =
          some ((words F args.reverse e.ops).reverse[i]'(by rwa [List.length_reverse])) :=
        List.getElem?_eq_getElem _
      rw [Operand.of, Operand.of, wordOf, wordOf, found, extend, pick_append found]

/-- Only the first `n` results. -/
def Extract.first (e : Extract) (n : Nat) : Extract := ⟨e.ops, e.outs.take n⟩

/-- The first results are the same. -/
theorem Extract.eval_first {F : Calls} {e : Extract} {args : List Word} {j n : Nat} (lt : j < n) :
    (e.first n).eval F args j = e.eval F args j := by
  rw [eval, eval, first, List.getElem?_take_of_lt lt]

end BtcLean.Impl.ISA.Tape
