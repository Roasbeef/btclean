import BtcLean.Impl.ISA.RV64.MultisigRecord
import BtcLean.Impl.ISA.RV64.MultisigTaking

/-!
  # The tables of btcd's RV64 opcodeCheckMultiSig

  After its first two loops the opcode has a table with the slices of the keys
  and a table with the addresses of the signature records. The top key and the
  top signature come first.

  Checked claims:
  * The tables keep their contents while the opcode writes its frame and the
    engine, and while the runtime allocates memory.
  * A new record goes to the next cell of the signature table.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The key table at `keys`, the signature table at `sigs` and the records
`recs` of the signatures that the opcode has taken. -/
structure Tables (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (keys sigs : Word) (recs : List Word) (m : Memory) :
    Prop where
  /-- The key table belongs to the opcode. -/
  keyBlock : Block p H I sp c.vm depth keys (24 * c.keys.length) m
  /-- The signature table belongs to the opcode. -/
  sigBlock : Block p H I sp c.vm depth sigs (8 * c.sigs.length) m
  /-- The two tables do not meet. -/
  apart : DisjointRead keys (24 * c.keys.length) sigs (8 * c.sigs.length)
  /-- The key table holds every key. -/
  rows : Rows keys c.keys c.keys.length m
  /-- The records belong to the opcode. -/
  blocks : ∀ rec ∈ recs, Block p H I sp c.vm depth rec 32 m
  /-- No record meets a table. -/
  clear : ∀ rec ∈ recs, DisjointRead rec 32 keys (24 * c.keys.length) ∧
    DisjointRead rec 32 sigs (8 * c.sigs.length)
  /-- No record meets the frame. -/
  away : ∀ rec ∈ recs, DisjointRead rec 32 sp 648
  /-- No two records meet. -/
  fresh : recs.Pairwise fun a b => DisjointRead a 32 b 32
  /-- The cells hold the addresses of the records. -/
  cells : ∀ j rec, recs[j]? = some rec → readLE m (sigs + word (8 * j)) 8 = rec
  /-- There is a signature for each record. -/
  few : recs.length ≤ c.sigs.length
  /-- The records hold the signatures. -/
  held : ∀ (j : Nat) rec x, recs[j]? = some rec → c.sigs.reverse[j]? = some x →
    Record flags rec x m

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp vm keys sigs new : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e d ops cost more k n off : Nat}
  {flags : Script.Flags} {script : List UInt8} {start m heap : Memory} {l : List (Nat × Word)}
  {recs : List Word} {rs : List (Word × Nat)} {x : Item}

/-- A cell of the signature table. -/
theorem Tables.cell (t : Tables p H I sp depth c flags keys sigs recs m) {j : Nat} {rec : Word}
    (at_ : recs[j]? = some rec) : 8 * j + 8 ≤ 8 * c.sigs.length := by
  have := (List.getElem?_eq_some_iff.mp at_).1
  have := t.few
  omega

/-- A stretch that spares the tables and the records. -/
theorem Tables.keep (t : Tables p H I sp depth c flags keys sigs recs m)
    (s : GoSpent H sp rs cost m heap) (one : Clear rs keys (24 * c.keys.length))
    (two : ∀ j < recs.length, Clear rs (sigs + word (8 * j)) 8)
    (all : ∀ rec ∈ recs, Clear rs rec 32) :
    Tables p H I sp depth c flags keys sigs recs heap where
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

/-- The ranges lie in the frame below the buffers or in the engine. -/
def Low (sp vm : Word) (rs : List (Word × Nat)) : Prop :=
  ∀ r ∈ rs, (∃ off, r.1 = sp + word off ∧ off + r.2 ≤ 520) ∨
    ∃ off, r.1 = vm + BitVec.ofNat 64 off ∧ off + r.2 ≤ 440

/-- A write to the frame. -/
theorem Low.frame (fits : off + n ≤ 520) : Low sp vm [(sp + word off, n)] := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  exact .inl ⟨off, rfl, fits⟩

/-- A write to the engine. -/
theorem Low.engine (fits : off + n ≤ 440) : Low sp vm [(vm + BitVec.ofNat 64 off, n)] :=
  fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact .inr ⟨off, rfl, fits⟩

/-- Such ranges miss every block. -/
theorem Block.clear_low (b : Block p H I sp c.vm depth new n m)
    (h : Paused p H I sp depth c start d ops cost l m) (low : Low sp c.vm rs) :
    Clear rs new n := by
  intro r mem
  rcases low r mem with ⟨off, at_, fits⟩ | ⟨off, at_, fits⟩ <;> rw [at_]
  · exact ((b.low h).field off _ fits).flip
  exact (b.engine.field off _ fits).flip

/-- Writes to the frame and to the engine spare the tables. -/
theorem Tables.spent (t : Tables p H I sp depth c flags keys sigs recs m)
    (h : Paused p H I sp depth c start d ops cost l m) (s : GoSpent H sp rs more m heap)
    (low : Low sp c.vm rs) : Tables p H I sp depth c flags keys sigs recs heap :=
  t.keep s (t.keyBlock.clear_low h low)
    (fun j lt => (t.sigBlock.clear_low h low).field _ 8 (by have := t.few; omega))
    fun rec mem => (t.blocks rec mem).clear_low h low

/-- A new object misses the tables and the records. -/
theorem Tables.miss (t : Tables p H I sp depth c flags keys sigs recs m)
    (free : ∀ i, i < n → ¬H.live m (new + word i)) :
    DisjointRead new n keys (24 * c.keys.length) ∧ DisjointRead new n sigs (8 * c.sigs.length) ∧
      ∀ rec ∈ recs, DisjointRead new n rec 32 :=
  ⟨GoHeap.free_apart free (t.keyBlock.own.safe.mono fun _ safe => safe.live),
    GoHeap.free_apart free (t.sigBlock.own.safe.mono fun _ safe => safe.live), fun rec mem =>
      GoHeap.free_apart free ((t.blocks rec mem).own.safe.mono fun _ safe => safe.live)⟩

/-- A new record in the next cell of the signature table. -/
theorem Tables.add (t : Tables p H I sp depth c flags keys sigs recs m)
    (block : Block p H I sp c.vm depth new 32 m)
    (off : DisjointRead new 32 keys (24 * c.keys.length) ∧
      DisjointRead new 32 sigs (8 * c.sigs.length) ∧ ∀ rec ∈ recs, DisjointRead new 32 rec 32)
    (away : DisjointRead new 32 sp 648)
    (cell : readLE m (sigs + word (8 * recs.length)) 8 = new) (few : recs.length < c.sigs.length)
    (held : ∀ x, c.sigs.reverse[recs.length]? = some x → Record flags new x m) :
    Tables p H I sp depth c flags keys sigs (recs ++ [new]) m where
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

end BtcLean.Impl.ISA.RV64.Multisig
