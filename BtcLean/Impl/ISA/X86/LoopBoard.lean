import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The engine during the change to the next script on x86-64

  Between two scripts Step reads and writes some fields of the engine. The proofs
  keep the known fields in a list. The fixed fields of the engine are inputs of
  the loop, and Step writes only a few ranges.

  Checked claims:
  * A store to one of these ranges updates the list.
  * Steps in the frame keep all known fields.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The ranges of the engine that Step writes after it cleared the altstack: the
two indices, the position of the last OP_CODESEPARATOR, the tokenizer and the
number of counted opcodes. The saved stack of a P2SH input is behind the
tokenizer, and Step does not write it here. -/
abbrev switchWords (vm : Word) : List (Word × Nat) :=
  [(vm + word 152, 16), (vm + word 168, 8), (vm + word 176, 88), (vm + word 376, 8)]

/-- The engine with the known fields `E`. -/
structure Board (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (m : Memory)
    (vm : Word) (E : Fields) : Prop where
  /-- The engine can be read, and it lies outside the stack. -/
  source : Source p H a m vm 440
  /-- It can be written. -/
  write_ : Span p.writable vm 440
  /-- Step may write the ranges. -/
  own : ∀ r ∈ switchWords vm, GoOwned p H a I r.1 r.2 m
  /-- The known fields. -/
  fields : Segwit.Holds m vm E
  /-- They lie in the engine. -/
  inside : ∀ q ∈ E, q.1 + q.2.1 ≤ 440

/-- The known fields after a store. -/
def updated (off k : Nat) (x : Word) (E : Fields) : Fields :=
  (off, k, x) :: E.filter fun q => decide (q.1 + q.2.1 ≤ off) || decide (off + k ≤ q.1)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g vm base pc fs v x : Word}
  {depth cost off k : Nat} {I J : Word → Prop} {start first m heap : Memory} {l E F : Fields}
  {rs : List (Word × Nat)} {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags}
  {post : State → Prop}

/-- Two fields of one object that do not overlap. -/
theorem fields_apart {i j n : Nat} (order : i + n ≤ j ∨ j + k ≤ i)
    (small : i + n ≤ 440 ∧ j + k ≤ 440) : DisjointRead (vm + word j) k (vm + word i) n :=
  ScriptStack.parts_apart vm order (by omega)

namespace Board

/-- Fewer known fields. -/
theorem forget {a : StackArea} (h : Board p H a I m vm E) (sub : ∀ q ∈ F, q ∈ E) :
    Board p H a I m vm F :=
  { h with
    fields := fun q mem => h.fields q (sub q mem)
    inside := fun q mem => h.inside q (sub q mem) }

/-- The value of a known field. -/
theorem holds (h : Board p H ⟨sp, depth, L.top⟩ I m vm E) (q : Nat × Nat × Word) (mem : q ∈ E) :
    readLE m (vm + word q.1) q.2.1 = q.2.2 := h.fields q mem

/-- A field can be read. -/
theorem get (h : Board p H ⟨sp, depth, L.top⟩ I m vm E) (user : Canonical p) (off k : Nat)
    (fits : off + k ≤ 440) : UserSpan p.readable (vm + word off) k :=
  user.read (h.source.1.field off k fits)

/-- A field is a slice for a callee. -/
theorem part {a : StackArea} (h : Source p H a m vm 440) (off k : Nat) (fits : off + k ≤ 440) :
    Source p H a m (vm + word off) k :=
  ⟨h.1.field off k fits, h.2.1.field off k fits, h.2.2.field off k fits⟩

/-- Steps in the frame keep the engine. -/
theorem kept (h : Board p H ⟨sp, depth, L.top⟩ I m vm E)
    (k : Kept p H L sp g depth J start m l cost heap) :
    Board p H ⟨sp, depth, L.top⟩ I heap vm E where
  source := h.source.grown k.effect.grown
  write_ := h.write_
  own r mem := (h.own r mem).after k.effect.grown
  fields q mem := (k.word (part h.source q.1 q.2.1 (h.inside q mem))).trans (h.fields q mem)
  inside := h.inside

/-- A store to a range that Step may write. -/
theorem write (user : Canonical p) (h : Board p H ⟨sp, depth, L.top⟩ I m vm E)
    (b : Stage p H L (switchWords vm) sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (o n : Nat) (cell : (vm + word o, n) ∈ switchWords vm)
    (off k : Nat) (place : o ≤ off ∧ off + k ≤ o + n ∧ o + n ≤ 440)
    (same : F = updated off k x E)
    (value : ∀ q, readLE (storeLE k q (vm + word off) v) (vm + word off) k = x)
    (run : ∀ q, q = storeLE k m (vm + word off) v →
      Stage p H L (switchWords vm) sp g depth I start first l cost q →
      Board p H ⟨sp, depth, L.top⟩ I q vm F → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (vm + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (vm + word off) v, fs⟩ post := by
  have at_ : vm + word off = vm + word o + word (off - o) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' place.1]
  refine b.store user text (h.own _ cell) cell (off - o) k at_ (by omega) fun q eq b e text =>
    run q eq b ⟨h.source.grown e.grown, h.write_, fun r mem => (h.own r mem).after e.grown,
      fun f mem => ?_, fun f mem => ?_⟩ text
  · subst same
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [eq]
      exact value m
    have ⟨old, away⟩ := List.mem_filter.mp mem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at away
    have small := h.inside f old
    rw [eq]
    exact ((fields_apart away ⟨small, by omega⟩).read_store _ _).trans (h.fields f old)
  · subst same
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only
      omega
    exact h.inside f (List.mem_filter.mp mem).1

end Board

/-- `board% e off k x` says that the engine holds the known field `x`. -/
macro (name := knownBoard) "board% " h:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Board.holds $h ($off, $k, $x) (by field_mem))

/-- Two memories with the same word hold the same bytes there. -/
theorem word_bytes {a : Word} (same : readLE heap a 8 = readLE m a 8) :
    ∀ i < 8, heap (a + word i) = m (a + word i) := by
  intro i lt
  have byte (m : Memory) : ((readLE m a 8) >>> (8 * i)).truncate 8 = m (a + word i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases i <;> interval_cases j <;> simp [readLE, word]
  rw [← byte heap, ← byte m, same]

/-- Words that have their old values are not a change. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.unchanged {a : Word} {n : Nat}
    (h : GoSpent H sp ((a, 8 * n) :: rs) cost m heap)
    (same : ∀ i < n, readLE heap (a + word (8 * i)) 8 = readLE m (a + word (8 * i)) 8) :
    GoSpent H sp rs cost m heap := by
  refine ⟨h.grown, fun x safe away => ?_⟩
  by_cases hit : 8 * n ≤ (x - a).toNat
  · exact h.kept x safe fun r mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hit
      · exact away r mem
  have eq : a + word (8 * ((x - a).toNat / 8)) + word ((x - a).toNat % 8) = x := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.div_add_mod, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := word_bytes (same ((x - a).toNat / 8) (by omega)) ((x - a).toNat % 8) (by omega)
  rwa [eq] at this

end BtcLean.Impl.ISA.X86.Loop
