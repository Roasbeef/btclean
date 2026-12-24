import BtcLean.Impl.ISA.GoObjects
import BtcLean.Impl.ISA.Spend.SigningEdits
import BtcLean.Impl.ISA.Spend.SigningRoom
import BtcLean.Impl.ISA.X86.LegacyOpening

/-!
  # The working copy of calcSignatureHash on x86-64

  The routine owns the four blocks of its transaction copy. The edits write
  the records, and the tables of pointers stay in place.

  Checked claims:
  * A write to the records keeps the frame, the blocks and the tables.
  * A step that writes only the frame and the runtime does so too.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The four blocks of a copy: the two tables and the two arrays of records. -/
def blocks (c : Copy) : List (Word × Nat) :=
  [(c.ins, 8 * c.numIn), (c.outs, 8 * c.numOut), (c.inRow, 96 * c.numIn),
    (c.outRow, 32 * c.numOut)]

/-- The routine started in the memory `mem`. In the memory `m` it has the
known words `l` in its frame, and it owns the copy `c`. -/
structure Working (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start mem : Memory) (l : Fields) (cost : Nat) (c : Copy) (m : Memory) : Prop where
  /-- The frame. -/
  kept : Kept p H layout sp g depth I start mem l cost m
  /-- The blocks. -/
  objects : GoObjects p H ⟨sp, depth, layout.top⟩ I (blocks c) mem m
  /-- Each input pointer leads to its record. -/
  slotsIn : ∀ j < c.numIn, readLE m (c.ins + word (8 * j)) 8 = c.input j
  /-- Each output pointer leads to its record. -/
  slotsOut : ∀ j < c.numOut, readLE m (c.outs + word (8 * j)) 8 = c.output j

variable {p : Permissions} {H : GoHeap} {sp g : Word} {depth cost more : Nat} {I : Word → Prop}
  {start mem m out : Memory} {l l' : Fields} {c : Copy} {r : Word × Nat}

/-- The generic blocks of the routine count from the word below its frame. -/
theorem above (k : Word) : sp - 8 + k = sp + (k - 8) := by bv_decide

/-- The routine can read its frame and the word below it. -/
theorem lowerRead (h : Kept p H layout sp g depth I start mem l cost m) (user : Canonical p)
    (deep : 8 ≤ depth) : UserSpan p.readable (sp - 8) 304 :=
  user.read (h.frame.held.low (k := 8) (n := 304) h.frame.held.read deep
    (by dsimp only [layout]; decide))

/-- It can write them too. -/
theorem lowerWrite (h : Kept p H layout sp g depth I start mem l cost m) (user : Canonical p)
    (deep : 8 ≤ depth) : UserSpan p.writable (sp - 8) 304 :=
  user.write (h.frame.held.low (k := 8) (n := 304) h.frame.held.write deep
    (by dsimp only [layout]; decide))

/-- The records are blocks. -/
theorem blocks_rows (one : r ∈ c.rows) : r ∈ blocks c := by
  simp only [Copy.rows, blocks, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
  exact .inr (.inr one)

/-- The tables lie apart from the records. -/
theorem Working.away (h : Working p H sp g depth I start mem l cost c m) (one : r ∈ c.rows) :
    DisjointRead r.1 r.2 c.ins (8 * c.numIn) ∧ DisjointRead r.1 r.2 c.outs (8 * c.numOut) := by
  have pairs := h.objects.apart
  simp only [blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at pairs
  simp only [Copy.rows, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact ⟨pairs.1.2.1.flip, pairs.2.1.1.flip⟩
  exact ⟨pairs.1.2.2.flip, pairs.2.1.2.flip⟩

/-- The arrays of records do not wrap or overlap. -/
theorem Working.room (h : Working p H sp g depth I start mem l cost c m) : Room c where
  fitsIn := by
    have := (h.objects.owned (c.inRow, 96 * c.numIn) (by simp [blocks])).read.1
    dsimp only at this
    omega
  fitsOut := by
    have := (h.objects.owned (c.outRow, 32 * c.numOut) (by simp [blocks])).read.1
    dsimp only at this
    omega
  apart := by
    have pairs := h.objects.apart
    simp only [blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at pairs
    exact pairs.2.2.1

/-- A write to one array of records. -/
theorem Working.wrote (h : Working p H sp g depth I start mem l cost c m) (one : r ∈ c.rows)
    (writes : Changes [r] m out) : Working p H sp g depth I start mem l cost c out := by
  have inside := blocks_rows one
  obtain ⟨ins, outs⟩ := h.away one
  exact {
    kept := h.kept.object (h.objects.owned r inside) (h.objects.free r inside) writes
    objects := h.objects.after (h.objects.wrote writes fun w mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact inside)
    slotsIn := fun j hj =>
      (writes.read ((Clear.single ins).field (8 * j) 8 (by omega))).trans (h.slotsIn j hj)
    slotsOut := fun j hj =>
      (writes.read ((Clear.single outs).field (8 * j) 8 (by omega))).trans (h.slotsOut j hj) }

/-- A step that writes only the frame and the runtime. -/
theorem Working.next (h : Working p H sp g depth I start mem l cost c m)
    (k : Kept p H layout sp g depth I start m l' more out) :
    Working p H sp g depth I start mem l' (cost + more) c out where
  kept := h.kept.join k
  objects := h.objects.after k.effect.grown
  slotsIn j hj := (k.load (.owned (h.objects.owned (c.ins, 8 * c.numIn) (by simp [blocks])))
    (8 * j) 8 (by dsimp only; omega)).trans (h.slotsIn j hj)
  slotsOut j hj := (k.load (.owned (h.objects.owned (c.outs, 8 * c.numOut) (by simp [blocks])))
    (8 * j) 8 (by dsimp only; omega)).trans (h.slotsOut j hj)

end BtcLean.Impl.ISA.X86.Legacy
