import BtcLean.Impl.ISA.Tape.Check
import BtcLean.Impl.ISA.Tape.Word

/-!
  # The words of a checked run

  Checked claims:
  * For arguments that respect their bounds there are numbered words that follow the operations.
    The checked equations and bounds hold for them.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A linear combination of numbered words. -/
def sumOf (w : Nat → Word) : List (Int × Operand) → Int
  | [] => 0
  | (c, a) :: rest => c * (a.of w).toNat + sumOf w rest

/-- Numbered words follow a list of operations. The last one has the number `last`. -/
structure Trace (F : Calls) (e : Extract) (last : Nat) (args : List Word) (w : Nat → Word) :
    Prop where
  /-- Each word is the result of its operation. -/
  step : ∀ {i : Nat} {op : Operation}, operationAt e.ops last i = some op → i ≤ last →
    w i = op.of F w
  /-- The arguments come first. -/
  arg : ∀ i, i < args.length → w i = args.getD i 0
  /-- The results. -/
  out : ∀ {j : Nat} {a : Operand}, e.outs[j]? = some a → e.eval F args j = a.of w

/-- The operations use earlier words, and the last word has the number `last`. -/
def Extract.numbered (e : Extract) (n last : Nat) : Bool :=
  (early n e.ops).1 && (last + 1).beq (n + e.ops.length)

variable {F : Calls} {e : Extract} {last : Nat} {args : List Word}

/-- There are words that follow the operations. -/
theorem Extract.trace (h : e.numbered args.length last = true) :
    Trace F e last args (wordOf F args e.ops) := by
  rw [numbered, Bool.and_eq_true] at h
  exact ⟨fun at_ le => wordOf_operation h.1 at_ (Nat.eq_of_beq_eq_true h.2) le,
    fun i lt => wordOf_argument lt, fun at_ => eval_of at_⟩

private theorem nat_of (a : Operand) :
    a.nat (words F args.reverse e.ops) = (a.of (wordOf F args e.ops)).toNat := by
  cases a <;> rfl

private theorem total_of (l : List (Int × Operand)) :
    total (words F args.reverse e.ops) l = sumOf (wordOf F args e.ops) l := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [total, sumOf, ih, nat_of]

/-- The words of a checked run. -/
theorem Extract.checked_trace {Ps : List Promise} {hs : List Nat} {equations : List Equation}
    {bounds : List (Operand × Nat)} (h : check Ps hs e.ops equations bounds = true)
    (numbers : e.numbered hs.length last = true) (kept : ∀ P ∈ Ps, P.Kept F)
    (fit : Within args hs) :
    ∃ w, Trace F e last args w ∧ (∀ q ∈ equations, (q.modulus : Int) ∣ sumOf w q.parts -
        q.target.eval (args.map fun x => (x.toNat : Int))) ∧
      ∀ l ∈ bounds, (l.1.of w).toNat ≤ l.2 := by
  obtain ⟨one, two⟩ := check_holds h kept fit
  refine ⟨_, Extract.trace (by rwa [fit.length_eq]), fun q mem => ?_, fun l mem => ?_⟩
  · rw [← total_of]
    exact one q mem
  · rw [← nat_of]
    exact two l mem

end BtcLean.Impl.ISA.Tape
