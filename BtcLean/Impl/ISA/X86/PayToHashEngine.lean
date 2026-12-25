import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.OpCheckSigItems

/-!
  # Known fields of the engine on x86-64

  Step reads and writes many fields of the engine at the end of a script. The
  proofs keep the known ones in a list, as they do for a frame.

  Checked claims:
  * A store to a field updates the list.
  * Frame writes, runtime calls and effects elsewhere keep all known fields.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid Holds)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

/-- The parts of the engine that Step writes between two scripts: the list of
scripts with its indices, the last OP_CODESEPARATOR, the tokenizer with the
saved stack, the length of the main stack and the number of counted opcodes. -/
def engineParts : List (Nat × Nat) := [(128, 40), (168, 8), (176, 112), (296, 8), (376, 8)]

/-- A field lies in one of these parts. -/
def covered (off k : Nat) : Bool :=
  engineParts.any fun q => decide (q.1 ≤ off) && decide (off + k ≤ q.1 + q.2)

/-- The addresses of these parts. -/
abbrev movedWords (vm : Word) : List (Word × Nat) :=
  [(vm + 128, 40), (vm + 168, 8), (vm + 176, 112), (vm + 296, 8), (vm + 376, 8)]

/-- The engine and the array of its main stack, with the fields `E` of the
engine. The proof may change the array and some parts of the engine. -/
structure Engine (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (m : Memory)
    (vm main : Word) (E : Fields) : Prop where
  /-- The engine can be read. -/
  whole : Source p H a m vm 440
  /-- The parts that change. -/
  own : ∀ r ∈ movedWords vm, GoOwned p H a I r.1 r.2 m
  /-- The array of the main stack. -/
  table : GoOwned p H a I main (24 * 1003) m
  /-- The two objects are different. -/
  apart : DisjointRead main (24 * 1003) vm 440
  /-- The known fields. -/
  fields : Holds m vm E
  /-- They lie in the engine. -/
  inside : ∀ q ∈ E, q.1 + q.2.1 ≤ 440

/-- The two objects that the end of a script changes. -/
abbrev engineWrites (vm main : Word) : List (Word × Nat) := movedWords vm ++ [(main, 24 * 1003)]

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g vm main base pc fs v x a : Word}
  {depth cost more n off k d top : Nat} {I J : Word → Prop} {start first m heap : Memory}
  {l E F : Fields} {rs : List (Word × Nat)} {code : Array (BitVec 8)} {r : Nat → Word}
  {f : Flags} {post : State → Prop} {A : StackArea}

/-- Two ranges of one object lie apart. -/
theorem fields_apart {i j : Nat} (order : i + k ≤ j ∨ j + n ≤ i) (one : i + k ≤ 2 ^ 32)
    (two : j + n ≤ 2 ^ 32) : DisjointRead (a + word i) k (a + word j) n := by
  intro z hz
  rw [show a + word j + BitVec.ofNat 64 z - (a + word i) = word (j + z) - word i by
    simp only [word, BitVec.ofNat_add]; bv_omega]
  simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j + z < 2 ^ 64 by omega)]
  rcases order with lt | gt
  · rw [show 2 ^ 64 - i + (j + z) = j + z - i + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A part of an object of the routine is such an object. -/
theorem part_owned {o : Word} {size : Nat} (own : GoOwned p H A I o size m)
    (j k : Nat) (fits : j + k ≤ size) : GoOwned p H A I (o + word j) k m where
  read := own.read.field j k fits
  write := own.write.field j k fits
  safe := own.safe.field j k fits
  off := own.off.field j k fits
  apart x mem := by
    have out := own.apart x mem
    have wide := own.read.1
    simp only [word]
    by_contra! inside
    have eq : x - o = x - (o + BitVec.ofNat 64 j) + BitVec.ofNat 64 j := by bv_omega
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat] at out
    omega

/-- A field lies in a part that changes. -/
theorem covered_part (h : covered off k = true) :
    ∃ r ∈ movedWords vm, ∃ j, vm + word off = r.1 + word j ∧ j + k ≤ r.2 := by
  simp only [covered, engineParts, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, or_false] at h
  have at_ (b : Nat) (le : b ≤ off) : vm + word off = vm + word b + word (off - b) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
  rcases h with h | h | h | h | h
  · exact ⟨_, .head _, _, at_ _ h.1, by dsimp only at *; omega⟩
  · exact ⟨_, .tail _ (.head _), _, at_ _ h.1, by dsimp only at *; omega⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), _, at_ _ h.1, by dsimp only at *; omega⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), _, at_ _ h.1, by dsimp only at *; omega⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), _, at_ _ h.1,
      by dsimp only at *; omega⟩

/-- The list entry of the changed field gets the new value. -/
def replaced (off k : Nat) (x : Word) (q : Nat × Nat × Word) : Nat × Nat × Word :=
  if q.1 = off then (off, k, x) else q

/-- The other known fields do not meet the changed one. -/
def spares (off k : Nat) (E : Fields) : Bool :=
  E.all fun q => decide (q.1 = off) || decide (q.1 + q.2.1 ≤ off) || decide (off + k ≤ q.1)

namespace Engine

/-- If the proof may change the whole engine, then it may change these parts. -/
theorem of_whole (own : GoOwned p H A I vm 440 m) (table : GoOwned p H A I main (24 * 1003) m)
    (apart : DisjointRead main (24 * 1003) vm 440) (fields : Holds m vm E)
    (inside : ∀ q ∈ E, q.1 + q.2.1 ≤ 440) : Engine p H A I m vm main E where
  whole := ⟨own.read, own.safe, own.off⟩
  own r mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact part_owned own 128 40 (by decide)
    · exact part_owned own 168 8 (by decide)
    · exact part_owned own 176 112 (by decide)
    · exact part_owned own 296 8 (by decide)
    · exact part_owned own 376 8 (by decide)
  table := table
  apart := apart
  fields := fields
  inside := inside

/-- Fewer known fields. -/
theorem forget (h : Engine p H A I m vm main E) (sub : ∀ q ∈ F, q ∈ E) :
    Engine p H A I m vm main F :=
  { h with
    fields := fun q mem => h.fields q (sub q mem)
    inside := fun q mem => h.inside q (sub q mem) }

/-- The value of a known field. -/
theorem holds (h : Engine p H A I m vm main E) (q : Nat × Nat × Word) (mem : q ∈ E) :
    readLE m (vm + word q.1) q.2.1 = q.2.2 := h.fields q mem

/-- A field can be read. -/
theorem get (h : Engine p H A I m vm main E) (user : Canonical p) (off k : Nat)
    (fits : off + k ≤ 440) : UserSpan p.readable (vm + word off) k :=
  user.read (h.whole.1.field off k fits)

/-- A field is a slice for a callee. -/
theorem source (h : Engine p H A I m vm main E) (off k : Nat) (fits : off + k ≤ 440) :
    Source p H A m (vm + word off) k :=
  ⟨h.whole.1.field off k fits, h.whole.2.1.field off k fits, h.whole.2.2.field off k fits⟩

/-- A part that the proof may change. -/
theorem part (h : Engine p H A I m vm main E) (off k : Nat) (inner : covered off k = true) :
    GoOwned p H A I (vm + word off) k m := by
  obtain ⟨r, mem, j, eq, fits⟩ := covered_part (vm := vm) inner
  rw [eq]
  exact part_owned (h.own r mem) j k fits

/-- An object that lies apart from the whole engine lies apart from its parts. -/
theorem _root_.BtcLean.Impl.ISA.X86.PayToHash.moved_clear {o : Word} {n : Nat}
    (apart : DisjointRead vm 440 o n) : Clear (movedWords vm) o n := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact apart.storeField 128 40 (by decide)
  · exact apart.storeField 168 8 (by decide)
  · exact apart.storeField 176 112 (by decide)
  · exact apart.storeField 296 8 (by decide)
  · exact apart.storeField 376 8 (by decide)

/-- An effect that spares the known fields. -/
theorem after {C : GoAssert} (h : Engine p H A I m vm main E)
    (e : GoEffect p C H A.sp rs cost m heap)
    (clear : ∀ q ∈ E, Clear rs (vm + word q.1) q.2.1) : Engine p H A I heap vm main E where
  whole := ⟨h.whole.1, h.whole.2.1.mono fun _ s => s.grown e.grown, h.whole.2.2⟩
  own r mem := (h.own r mem).after e.grown
  table := h.table.after e.grown
  apart := h.apart
  fields q mem := (e.read (h.source q.1 q.2.1 (h.inside q mem)).2.1 (clear q mem)).trans
    (h.fields q mem)
  inside := h.inside

/-- Frame writes and runtime calls spare the engine. -/
theorem kept (h : Engine p H ⟨sp, depth, L.top⟩ I m vm main E)
    (k : Kept p H L sp g depth J start m l cost heap) :
    Engine p H ⟨sp, depth, L.top⟩ I heap vm main E :=
  h.after k.effect fun q mem => k.clear (h.source q.1 q.2.1 (h.inside q mem))

/-- The objects as a callee sees them. -/
theorem callee (h : Engine p H A I m vm main E) (frame : GoFrame p H A g J start m)
    (deep : k + d ≤ A.depth) (fits : top ≤ k + A.top) :
    Engine p H (A.callee k d top) I m vm main E :=
  { h with
    whole := ⟨h.whole.1, h.whole.2.1.mono fun _ s => frame.held.safe s (by omega),
      h.whole.2.2.mono fun _ s => frame.held.off_callee s deep fits⟩
    own := fun r mem => (h.own r mem).callee frame deep fits
    table := h.table.callee frame deep fits }

/-- An effect on one known field. -/
theorem change {C : GoAssert} (h : Engine p H A I m vm main E)
    (e : GoEffect p C H A.sp rs cost m heap) (off k : Nat) (fits : off + k ≤ 440)
    (value : readLE heap (vm + word off) k = x)
    (clear : ∀ q ∈ E, q.1 ≠ off → Clear rs (vm + word q.1) q.2.1)
    (same : F = E.map (replaced off k x)) : Engine p H A I heap vm main F where
  whole := ⟨h.whole.1, h.whole.2.1.mono fun _ s => s.grown e.grown, h.whole.2.2⟩
  own r mem := (h.own r mem).after e.grown
  table := h.table.after e.grown
  apart := h.apart
  fields q mem := by
    subst same
    obtain ⟨q', old, rfl⟩ := List.mem_map.mp mem
    unfold replaced
    split
    · exact value
    next ne =>
      exact (e.read (h.source q'.1 q'.2.1 (h.inside q' old)).2.1 (clear q' old ne)).trans
        (h.fields q' old)
  inside q mem := by
    subst same
    obtain ⟨q', old, rfl⟩ := List.mem_map.mp mem
    unfold replaced
    split
    · exact fits
    exact h.inside q' old

/-- A block stores to a field of the engine. -/
theorem write (user : Canonical p)
    (h : Engine p H ⟨sp, depth, L.top⟩ I m vm main E) (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (F : Fields)
    (same : F = E.map (replaced off k x)) (free : spares off k E = true) (fits : off + k ≤ 440)
    (value : ∀ q, readLE (storeLE k q (vm + word off) v) (vm + word off) k = x)
    (run : ∀ q, q = storeLE k m (vm + word off) v →
      Stage p H L rs sp g depth I start first l cost q →
      Engine p H ⟨sp, depth, L.top⟩ I q vm main F →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : covered off k = true := by decide) :
    UserSpan p.writable (vm + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (vm + word off) v, fs⟩ post := by
  obtain ⟨o, mem, j, at_, within⟩ := covered_part (vm := vm) inner
  refine b.store user text (h.own o mem) (mine o mem) j k at_ within fun q eq b _ text => ?_
  have e : GoEffect p writerAssert H sp [(vm + word off, k)] 0 m q :=
    (h.part off k inner).own (List.mem_singleton_self _) (by
      rw [eq]
      exact .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _)
  refine run q eq b (h.change e off k fits (by rw [eq]; exact value m) (fun q' mem ne r' one => ?_)
    same) text
  obtain rfl := List.mem_singleton.mp one
  have small := h.inside q' mem
  have order := List.all_eq_true.mp free q' mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at order
  exact fields_apart (by omega) (by omega) (by omega)

/-- The stack header as the opcode routines need it. -/
theorem items (h : Engine p H A I m vm main E) (table : (288, 8, main) ∈ E)
    (limit : (304, 8, word 1003) ∈ E) (room : n < 1003) : Items p H A I m vm main n 1003 where
  table := ⟨h.source 288 8 (by decide), h.holds _ table⟩
  count := h.part 296 8 (by decide)
  limit := ⟨h.source 304 8 (by decide), h.holds _ limit⟩
  room := room
  small := by decide
  slot := part_owned h.table (24 * n) 24 (by omega)
  apart := (h.apart.field 296 8 (by decide)).flip.field (24 * n) 24 (by omega)

end Engine

/-- `field% e off k x` says that the engine holds the known field `x`. -/
macro (name := knownField) "field% " h:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Engine.holds $h ($off, $k, $x) (by field_mem))

end BtcLean.Impl.ISA.X86.PayToHash
