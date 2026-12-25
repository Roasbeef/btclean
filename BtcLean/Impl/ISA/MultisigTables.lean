import BtcLean.Impl.ISA.MultisigBlock
import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.MultisigRecord
import BtcLean.Impl.ISA.MultisigRows

/-!
  # The tables of btcd's opcodeCheckMultiSig after its first two loops

  The opcode has a table with the slices of the keys and a table with the
  addresses of the signature records. The top key and the top signature come
  first. The numbers `low`, `high` and `rest` are those of `Block`, and the
  frame with the words of the caller has `top` bytes.

  Checked claims:
  * The tables keep their contents while the opcode writes its frame and the
    engine, and while the runtime allocates memory.
  * A new record goes to the next cell of the signature table.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The key table at `keys`, the signature table at `sigs` and the records
`recs` of the signatures that the opcode has taken. -/
structure Tables (low high rest top : Nat) (p : Permissions) (H : GoHeap) (I : Word → Prop)
    (sp : Word) (depth : Nat) (c : Call) (flags : Script.Flags) (keys sigs : Word)
    (recs : List Word) (m : Memory) : Prop where
  /-- The key table belongs to the opcode. -/
  keyBlock : Block low high rest p H I sp c.vm depth keys (24 * c.keys.length) m
  /-- The signature table belongs to the opcode. -/
  sigBlock : Block low high rest p H I sp c.vm depth sigs (8 * c.sigs.length) m
  /-- The two tables do not meet. -/
  apart : DisjointRead keys (24 * c.keys.length) sigs (8 * c.sigs.length)
  /-- The key table holds every key. -/
  rows : Rows keys c.keys c.keys.length m
  /-- The records belong to the opcode. -/
  blocks : ∀ rec ∈ recs, Block low high rest p H I sp c.vm depth rec 32 m
  /-- No record meets a table. -/
  clear : ∀ rec ∈ recs, DisjointRead rec 32 keys (24 * c.keys.length) ∧
    DisjointRead rec 32 sigs (8 * c.sigs.length)
  /-- No record meets the frame. -/
  away : ∀ rec ∈ recs, DisjointRead rec 32 sp top
  /-- No two records meet. -/
  fresh : recs.Pairwise fun a b => DisjointRead a 32 b 32
  /-- The cells hold the addresses of the records. -/
  cells : ∀ j rec, recs[j]? = some rec → readLE m (sigs + word (8 * j)) 8 = rec
  /-- There is a signature for each record. -/
  few : recs.length ≤ c.sigs.length
  /-- The records hold the signatures. -/
  held : ∀ (j : Nat) rec x, recs[j]? = some rec → c.sigs.reverse[j]? = some x →
    Record flags rec x m

variable {low high rest top : Nat} {p : Permissions} {H : GoHeap} {I : Word → Prop}
  {sp g keys sigs new : Word} {depth : Nat} {c : Call} {cost n : Nat} {flags : Script.Flags}
  {start m heap : Memory} {recs : List Word} {rs : List (Word × Nat)} {x : Item}

/-- A cell of the signature table. -/
theorem Tables.cell (t : Tables low high rest top p H I sp depth c flags keys sigs recs m)
    {j : Nat} {rec : Word}
    (at_ : recs[j]? = some rec) : 8 * j + 8 ≤ 8 * c.sigs.length := by
  have := (List.getElem?_eq_some_iff.mp at_).1
  have := t.few
  omega

/-- A stretch that spares the tables and the records. -/
theorem Tables.keep (t : Tables low high rest top p H I sp depth c flags keys sigs recs m)
    (s : GoSpent H sp rs cost m heap) (one : Clear rs keys (24 * c.keys.length))
    (two : ∀ j < recs.length, Clear rs (sigs + word (8 * j)) 8)
    (all : ∀ rec ∈ recs, Clear rs rec 32) :
    Tables low high rest top p H I sp depth c flags keys sigs recs heap where
  keyBlock := t.keyBlock.spent s
  sigBlock := t.sigBlock.spent s
  apart := t.apart
  rows := t.rows.spent s t.keyBlock.own.safe le_rfl one
  blocks rec mem := (t.blocks rec mem).spent s
  clear := t.clear
  away := t.away
  fresh := t.fresh
  cells j rec at_ :=
    (s.read (t.sigBlock.own.safe.field _ 8 (t.cell at_))
      (two j (List.getElem?_eq_some_iff.mp at_).1)).trans (t.cells j rec at_)
  few := t.few
  held j rec x at_ sig := by
    have mem := List.mem_of_getElem? at_
    exact (t.held j rec x at_ sig).same fun off n fits =>
      s.read ((t.blocks rec mem).own.safe.field off n fits) ((all rec mem).field off n fits)

/-- Writes to the frame and to the engine spare the tables. -/
theorem Tables.spent (t : Tables low high rest top p H I sp depth c flags keys sigs recs m)
    (f : GoFrame p H ⟨sp, depth, low⟩ g I start m) (s : GoSpent H sp rs cost m heap)
    (inner : Low low sp c.vm rs) :
    Tables low high rest top p H I sp depth c flags keys sigs recs heap :=
  t.keep s (t.keyBlock.clear_low f inner)
    (fun j lt => (t.sigBlock.clear_low f inner).field _ 8 (by have := t.few; omega))
    fun rec mem => (t.blocks rec mem).clear_low f inner

/-- A new object misses the tables and the records. -/
theorem Tables.miss (t : Tables low high rest top p H I sp depth c flags keys sigs recs m)
    (free : ∀ i, i < n → ¬H.live m (new + word i)) :
    DisjointRead new n keys (24 * c.keys.length) ∧ DisjointRead new n sigs (8 * c.sigs.length) ∧
      ∀ rec ∈ recs, DisjointRead new n rec 32 :=
  ⟨GoHeap.free_apart free (t.keyBlock.own.safe.mono fun _ safe => safe.live),
    GoHeap.free_apart free (t.sigBlock.own.safe.mono fun _ safe => safe.live), fun rec mem =>
      GoHeap.free_apart free ((t.blocks rec mem).own.safe.mono fun _ safe => safe.live)⟩

/-- A new record in the next cell of the signature table. -/
theorem Tables.add (t : Tables low high rest top p H I sp depth c flags keys sigs recs m)
    (block : Block low high rest p H I sp c.vm depth new 32 m)
    (off : DisjointRead new 32 keys (24 * c.keys.length) ∧
      DisjointRead new 32 sigs (8 * c.sigs.length) ∧ ∀ rec ∈ recs, DisjointRead new 32 rec 32)
    (away : DisjointRead new 32 sp top)
    (cell : readLE m (sigs + word (8 * recs.length)) 8 = new) (few : recs.length < c.sigs.length)
    (held : ∀ x, c.sigs.reverse[recs.length]? = some x → Record flags new x m) :
    Tables low high rest top p H I sp depth c flags keys sigs (recs ++ [new]) m where
  keyBlock := t.keyBlock
  sigBlock := t.sigBlock
  apart := t.apart
  rows := t.rows
  blocks rec mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact t.blocks rec mem
    exact List.mem_singleton.mp mem ▸ block
  clear rec mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact t.clear rec mem
    exact List.mem_singleton.mp mem ▸ ⟨off.1, off.2.1⟩
  away rec mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact t.away rec mem
    exact List.mem_singleton.mp mem ▸ away
  fresh := by
    refine List.pairwise_append.mpr ⟨t.fresh, .cons (fun _ no => by cases no) .nil,
      fun a mem b one => ?_⟩
    exact List.mem_singleton.mp one ▸ (off.2.2 a mem).flip
  cells j rec at_ := by
    rcases Nat.lt_or_ge j recs.length with lt | ge
    · exact t.cells j rec ((List.getElem?_append_left lt).symm.trans at_)
    obtain ⟨rfl, rfl⟩ : j = recs.length ∧ rec = new := by
      rw [List.getElem?_append_right ge] at at_
      have := (List.getElem?_eq_some_iff.mp at_).1
      have zero : j - recs.length = 0 := by simpa using this
      rw [zero] at at_
      exact ⟨by omega, (Option.some.inj at_).symm⟩
    exact cell
  few := by simpa using few
  held j rec x at_ sig := by
    rcases Nat.lt_or_ge j recs.length with lt | ge
    · exact t.held j rec x ((List.getElem?_append_left lt).symm.trans at_) sig
    obtain ⟨rfl, rfl⟩ : j = recs.length ∧ rec = new := by
      rw [List.getElem?_append_right ge] at at_
      have := (List.getElem?_eq_some_iff.mp at_).1
      have zero : j - recs.length = 0 := by simpa using this
      rw [zero] at at_
      exact ⟨by omega, (Option.some.inj at_).symm⟩
    exact held x sig

end BtcLean.Impl.ISA.Multisig
