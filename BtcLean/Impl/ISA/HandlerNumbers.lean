import BtcLean.Impl.ISA.HandlerStage
import BtcLean.Impl.ISA.LoopStackPart
import BtcLean.Impl.ISA.Spend.NumberEncode

/-!
  # Opcodes on numbers

  btcd's arithmetic and comparison opcodes pop one, two or three numbers and
  push one. The Script rules check the length of the stack first and read the
  numbers from below. btcd pops and reads one after the other. This module
  states the rule in btcd's order.

  Checked claims:
  * Both orders fail on the same stacks and give the same new stack. Only the
    kind of the error can differ.
  * The state at the entry of an opcode gives the facts about the main stack.
  * A stack with the pushed result meets the contract of the loop.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script BtcLean.Script.Interpreter

/-- Pop and read `n` more numbers, then push a function of all of them. The
list `got` has the numbers so far, with the first one that was popped at its
head. -/
def numbers (value : List Int → Int) : Nat → List Int → List (List UInt8) →
    Except ScriptError (List (List UInt8))
  | 0, got, rest => .ok (ScriptNum.encode (value got) :: rest)
  | _ + 1, _, [] => .error .invalidStackOperation
  | n + 1, got, x :: rest => match readNumber x with
    | .ok v => numbers value n (got ++ [v]) rest
    | .error e => .error e

/-- Two results of a rule that differ at most in the kind of the error. -/
def Same {α : Type} (a b : Except ScriptError α) : Prop := a.toOption = b.toOption

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {n : Int} {st : ExecState}
  {bytes : List UInt8} {f : Int → Int} {g : Int → Int → Int}

/-- A number of at most four bytes fits a signed 32-bit word. -/
theorem read_small (h : readNumber bytes = .ok n) : n.natAbs < 2 ^ 31 := by
  unfold readNumber at h
  cases eq : ScriptNum.read false 4 bytes with
  | none => rw [eq] at h; cases h
  | some k =>
    rw [eq] at h
    cases h
    have := ScriptNum.abs_lt_of_read_eq_some eq
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

/-- The rule with one operand, on the main stack. -/
def unaryStack (f : Int → Int) (stack : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match stack with
  | [] => .error .invalidStackOperation
  | x :: rest => do
    let n ← readNumber x
    .ok (ScriptNum.encode (f n) :: rest)

/-- The rule with two operands, on the main stack. -/
def binaryStack (f : Int → Int → Int) (stack : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match stack with
  | x2 :: x1 :: rest => do
    let a ← readNumber x1
    let b ← readNumber x2
    .ok (ScriptNum.encode (f a b) :: rest)
  | _ => .error .invalidStackOperation

/-- The rule of OP_WITHIN, on the main stack. -/
def withinStack (stack : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  match stack with
  | high :: low :: x :: rest => do
    let x ← readNumber x
    let low ← readNumber low
    let high ← readNumber high
    .ok (encodeBool (decide (low ≤ x ∧ x < high)) :: rest)
  | _ => .error .invalidStackOperation

/-- The rule with one operand only changes the main stack. -/
theorem unary_stack : unary f st = (unaryStack f st.stack).map fun s => { st with stack := s } := by
  unfold unary unaryStack
  rcases st.stack with _ | ⟨x, rest⟩
  · rfl
  cases one : readNumber x <;> simp [one, Except.map, bind, Except.bind]

/-- The rule with two operands only changes the main stack. -/
theorem binary_stack :
    binary g st = (binaryStack g st.stack).map fun s => { st with stack := s } := by
  unfold binary binaryStack
  rcases st.stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  cases one : readNumber x <;> cases two : readNumber y <;>
    simp [one, two, Except.map, bind, Except.bind]

/-- The rule of OP_WITHIN only changes the main stack. -/
theorem within_stack :
    within st = (withinStack st.stack).map fun s => { st with stack := s } := by
  unfold within withinStack
  rcases st.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  cases one : readNumber x <;> cases two : readNumber y <;> cases three : readNumber z <;>
    simp [one, two, three, Except.map, bind, Except.bind]

/-- One pop and the rule with one operand. -/
theorem numbers_unary {stack : List (List UInt8)} :
    Same (numbers (fun got => f got[0]!) 1 [] stack) (unaryStack f stack) := by
  unfold Same unaryStack
  rcases stack with _ | ⟨x, rest⟩
  · rfl
  cases one : readNumber x <;> simp [numbers, one, Except.toOption, bind, Except.bind]

/-- Two pops and the rule with two operands. -/
theorem numbers_binary {stack : List (List UInt8)} :
    Same (numbers (fun got => g got[1]! got[0]!) 2 [] stack) (binaryStack g stack) := by
  unfold Same binaryStack
  rcases stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · cases one : readNumber x <;> simp [numbers, one, Except.toOption]
  cases one : readNumber x <;> cases two : readNumber y <;>
    simp [numbers, one, two, Except.toOption, bind, Except.bind]

/-- Three pops and the rule of OP_WITHIN. -/
theorem numbers_within {stack : List (List UInt8)} :
    Same (numbers (fun got => boolNumber (got[1]! ≤ got[2]! ∧ got[2]! < got[0]!)) 3 [] stack)
      (withinStack stack) := by
  unfold Same withinStack
  rcases stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rfl
  · cases one : readNumber x <;> simp [numbers, one, Except.toOption]
  · cases one : readNumber x <;> cases two : readNumber y <;>
      simp [numbers, one, two, Except.toOption]
  have bool (q : Prop) [Decidable q] : ScriptNum.encode (boolNumber q) = encodeBool (decide q) := by
    unfold boolNumber encodeBool
    by_cases yes : q
    · simp only [yes]
      decide +kernel
    · simp only [yes]
      decide +kernel
  cases one : readNumber x <;> cases two : readNumber y <;> cases three : readNumber z <;>
    simp [numbers, one, two, three, Except.toOption, bind, Except.bind, bool]

/-- What an opcode returns: nil and a stack that holds the result of the rule,
or an error. -/
def Answer (G : Ground) (m : Memory) (out : Except ScriptError (List (List UInt8))) (err : Word)
    (heap : Memory) : Prop :=
  match out with
  | .ok stack => err = 0 ∧ ∃ (J : Word → Prop) (items : List Item),
      (∀ x, J x → G.H.live heap x ∧ ¬G.H.live m x) ∧ stack = items.map Item.bytes ∧
      Stacked G.p (fun x => G.I x ∨ J x) heap (G.vm + 296) G.main G.rows items
  | .error _ => err ≠ 0

/-- The kind of an error does not matter. -/
theorem Answer.same {G : Ground} {a b : Except ScriptError (List (List UInt8))}
    (h : Answer G m a err heap) (same : Same a b) : Answer G m b err heap := by
  unfold Same at same
  cases a <;> cases b <;> cases same <;> exact h

/-- A stack with one new item is an answer. -/
theorem Pushed.answer {G : Ground} {rest : List Item} (h : Pushed G rest bytes m heap) :
    Answer G m (.ok (bytes :: rest.map Item.bytes)) 0 heap := by
  obtain ⟨J, x, new, rfl, stack⟩ := h
  exact ⟨rfl, J, x :: rest, new, rfl, stack⟩

/-- The fixed values of an opcode function that the loop calls. -/
def ground (j : Job) (v : Visit) (m : Memory) : Ground :=
  ⟨j.p, j.H, v.g, v.I, m, j.pl.vm, j.pl.main, j.pl.rows⟩

/-- The state of the loop gives the facts about the main stack. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Holds.stage {p : Permissions} {H : GoHeap} {a : StackArea}
    {g conds : Word} {I : Word → Prop} {ctx : Context} {pl : Place} {room : Nat}
    (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m) :
    Stage ⟨p, H, g, I, m, pl.vm, pl.main, pl.rows⟩ a m := by
  have e := h.engine
  have own (i : Nat) {r : Word × Nat} (eq : (cells pl conds room ctx.sigVersion)[i]? = some r) :
      GoOwned p H a I r.1 r.2 m := h.owned r (List.mem_of_getElem? eq)
  refine ⟨f, ⟨e.lined.1, e.lined.2.1⟩, e.read, ⟨?_, ?_⟩, ⟨e.main.1, e.main.2, e.lax.1⟩,
    ⟨e.wide.1, e.short⟩, own 1 (r := (pl.vm + 296, 8)) rfl,
    own 5 (r := (pl.main, 24 * pl.rows)) rfl, ?_⟩
  · exact e.fixed (pl.vm + 288, 8) (by simp [fixedWords])
  · exact e.fixed (pl.vm + 304, 24) (by simp [fixedWords])
  exact Apart.reads (n := 8) (List.pairwise_iff_getElem.mp h.apart 1 5
    (by simp [cells, openWords]) (by simp [cells, openWords]) (by decide))

/-- The loop gives an opcode function the facts about the main stack. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Given.stage (h : Given j v m) :
    Stage (ground j v m) v.a m := h.holds.stage h.frame

/-- The items on the main stack at the entry. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Given.items (h : Given j v m) :
    ∃ items, v.st.stack = items.map Item.bytes ∧ Items (ground j v m) items m ∧
      items.length + adds v.op ≤ j.pl.rows := by
  obtain ⟨items, eq, stack⟩ := h.holds.stack
  have small := h.small.1
  rw [eq, List.length_map] at small
  exact ⟨items, eq, stack, by omega⟩

/-- An answer meets the contract of the loop. -/
theorem Answer.after {out : Except ScriptError (List (List UInt8))} {cost : Nat}
    (h : Answer (ground j v m) m out err heap) (fee : cost ≤ j.fee)
    (spent : GoSpent j.H v.a.sp (spots j.pl.vm j.pl.main j.pl.rows (v.a.sp + word 8) 40) cost m
      heap) :
    StackAfter j v m out err heap :=
  ⟨spent.wider (fun _ h => h) fee, h⟩

end BtcLean.Impl.ISA.Handler
