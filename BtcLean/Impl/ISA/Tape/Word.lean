import BtcLean.Impl.ISA.Tape.Extract

/-!
  # The words of a run by number

  Checked claims:
  * If each operation uses earlier words, then each word is the result of its operation.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The word with a number. The arguments come first. -/
def wordOf (F : Calls) (args : List Word) (ops : List Operation) (i : Nat) : Word :=
  (pick (words F args.reverse ops) i).getD 0

/-- The value of an operand. -/
def Operand.of (f : Nat → Word) : Operand → Word
  | node i => f i
  | const c => BitVec.ofNat 64 c

/-- The operand is one of the first words. -/
def Operand.early (n : Nat) : Operand → Bool
  | node i => Nat.blt i n
  | const _ => true

namespace Operation

/-- The result of an operation. -/
def of (F : Calls) (f : Nat → Word) : Operation → Word
  | binary op a b => op.apply (a.of f) (b.of f)
  | carry a b c => BitVec.ofNat 64 (((a.of f).toNat + (b.of f).toNat + (c.of f).toNat) / 2 ^ 64)
  | borrow a b c => bit (Nat.blt (a.of f).toNat ((b.of f).toNat + (c.of f).toNat))
  | choose c a b => match c.of f == 0 with
    | true => b.of f
    | false => a.of f
  | call g args j => F g (args.map (·.of f)) j

/-- The operation uses the first words. -/
def early (n : Nat) : Operation → Bool
  | binary _ a b => a.early n && b.early n
  | carry a b c => a.early n && b.early n && c.early n
  | borrow a b c => a.early n && b.early n && c.early n
  | choose c a b => c.early n && a.early n && b.early n
  | call _ args _ => args.all (·.early n)

end Operation

/-- Each operation uses earlier words. The number of words is the second component. -/
def early (n : Nat) : List Operation → Bool × Nat
  | [] => (true, n)
  | op :: rest => match early n rest with
    | (true, k) => (op.early k, k + 1)
    | (false, k) => (false, k)

/-- The operation that gives the word with a number, in a list of `n + 1` operations. -/
def operationAt (ops : List Operation) (n i : Nat) : Option Operation := ops[n - i]?

variable {F : Calls} {ws args : List Word} {ops : List Operation} {f : Nat → Word} {n i : Nat}
  {op : Operation}

private theorem words_length : (words F args ops).length = args.length + ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [words, List.length_cons, ih, List.length_cons, Nat.add_assoc]

private theorem early_count (h : (early n ops).1 = true) : (early n ops).2 = n + ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    unfold early at h ⊢
    split at h
    · rename_i k eq
      rw [eq] at ih
      have := ih rfl
      dsimp only at this ⊢
      rw [this, List.length_cons, Nat.add_assoc]
    · contradiction

private theorem operand_of {a : Operand} (agree : ∀ i, i < ws.length → pick ws i = some (f i))
    (h : a.early ws.length = true) : a.value ws = some (a.of f) := by
  cases a with
  | node i => exact agree i (Nat.blt_eq.mp h)
  | const c => rfl

private theorem operands_of (agree : ∀ i, i < ws.length → pick ws i = some (f i)) :
    ∀ {l : List Operand}, l.all (·.early ws.length) = true →
      Operand.values ws l = some (l.map (·.of f))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Operand.values, operand_of agree h.1, operands_of agree h.2]
    rfl

private theorem operation_of (agree : ∀ i, i < ws.length → pick ws i = some (f i))
    (h : op.early ws.length = true) : op.value F ws = some (op.of F f) := by
  cases op with
  | binary op a b =>
    rw [Operation.early, Bool.and_eq_true] at h
    rw [Operation.value, operand_of agree h.1, operand_of agree h.2]
    rfl
  | carry a b c =>
    rw [Operation.early, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Operation.value, operand_of agree h.1.1, operand_of agree h.1.2, operand_of agree h.2]
    rfl
  | borrow a b c =>
    rw [Operation.early, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Operation.value, operand_of agree h.1.1, operand_of agree h.1.2, operand_of agree h.2]
    rfl
  | choose c a b =>
    rw [Operation.early, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Operation.value, operand_of agree h.1.1, Operation.of]
    dsimp only
    split <;> rename_i eq <;> rw [eq]
    · exact operand_of agree h.2
    · exact operand_of agree h.1.2
  | call g args j =>
    rw [Operation.value, operands_of agree h]
    rfl

private theorem pick_length (h : i < ws.length) : ∃ x, pick ws i = some x :=
  ⟨ws.reverse[i]'(by rwa [List.length_reverse]), List.getElem?_eq_getElem _⟩

private theorem pick_append {i : Nat} {x : Word} {rest : List Operation} :
    ∀ {last : List Operation}, pick (words F ws rest) i = some x →
      pick (words F ws (last ++ rest)) i = some x
  | [], h => h
  | _ :: last, h => pick_cons (pick_append (last := last) h)

private theorem early_append {k : Nat} {rest : List Operation} : ∀ {last : List Operation},
    (early k (last ++ rest)).1 = true → (early k rest).1 = true
  | [], h => h
  | op :: last, h => by
    rw [List.cons_append, early] at h
    split at h
    · rename_i eq
      exact early_append (last := last) (by rw [eq])
    · contradiction

/-- Each word is the result of its operation. -/
theorem wordOf_operation {m : Nat} (h : (early args.length ops).1 = true)
    (at_ : operationAt ops m i = some op) (last : m + 1 = args.length + ops.length)
    (le : i ≤ m) :
    wordOf F args ops i = op.of F (wordOf F args ops) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  generalize front : ops.take (m - i) = xs
  generalize back : ops.drop (m - i + 1) = rest
  have split_ : ops = xs ++ op :: rest := by
    rw [← front, ← back, ← eq, List.getElem_cons_drop, List.take_append_drop]
  have length : args.length + rest.length = i := by
    rw [← back, List.length_drop]
    omega
  have size : (words F args.reverse rest).length = i := by
    rw [words_length, List.length_reverse, length]
  have agree (k : Nat) (small : k < (words F args.reverse rest).length) :
      pick (words F args.reverse rest) k = some (wordOf F args ops k) := by
    obtain ⟨x, found⟩ := pick_length small
    rw [found, wordOf, split_, show xs ++ op :: rest = (xs ++ [op]) ++ rest by simp,
      pick_append found]
    rfl
  have fine : op.early (words F args.reverse rest).length = true := by
    have part := early_append (last := xs) (split_ ▸ h)
    rw [early] at part
    split at part
    · rename_i k eq
      have count := early_count (n := args.length) (ops := rest) (by rw [eq])
      rw [eq] at count
      rwa [size, ← length, ← count]
    · contradiction
  have value : pick (words F args.reverse (op :: rest)) i =
      some (op.of F (wordOf F args ops)) := by
    rw [words, operation_of agree fine]
    have := pick_last (words := words F args.reverse rest)
      (w := op.of F (wordOf F args ops))
    rwa [size] at this
  rw [wordOf, split_, pick_append value, ← split_]
  rfl

/-- An argument. -/
theorem wordOf_argument (lt : i < args.length) : wordOf F args ops i = args.getD i 0 := by
  have : pick (words F args.reverse ops) i = some (args.getD i 0) := by
    induction ops with
    | nil =>
      rw [words, pick, List.reverse_reverse, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem lt]
      rfl
    | cons op ops ih => exact pick_cons ih
  rw [wordOf, this]
  rfl

/-- A result. -/
theorem eval_of {e : Extract} {j : Nat} {a : Operand} (at_ : e.outs[j]? = some a) :
    e.eval F args j = a.of (wordOf F args e.ops) := by
  rw [Extract.eval, at_]
  cases a with
  | node i => rfl
  | const c => rfl

end BtcLean.Impl.ISA.Tape
