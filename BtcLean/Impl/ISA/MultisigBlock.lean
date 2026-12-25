import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.GoSpent

/-!
  # The tables of btcd's opcodeCheckMultiSig

  The opcode keeps the keys and the signatures in two tables. A short table
  lies in a buffer of the frame. The buffers fill the offsets from `low` to
  `high`, and `rest` bytes of the frame and of its caller follow. A long table
  is a heap object. Either way the table is aligned and lies outside the words
  of the frame, the inputs and the engine.

  Checked claims:
  * A fresh heap object is such a table, and so is each buffer of the frame.
  * Writes to the lower part of the frame and to the engine spare the table.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A table of `n` bytes at `o`. -/
structure Block (low high rest : Nat) (p : Permissions) (H : GoHeap) (I : Word → Prop)
    (sp vm : Word) (depth : Nat) (o : Word) (n : Nat) (m : Memory) : Prop where
  /-- The opcode owns the table. -/
  own : GoOwned p H ⟨sp, depth, low⟩ I o n m
  /-- It is aligned. -/
  align : o.toNat % 8 = 0
  /-- It lies outside the words above the buffers. -/
  high : DisjointRead o n (sp + word high) rest
  /-- It lies outside the engine. -/
  engine : DisjointRead o n vm 440

/-- The ranges lie in the frame below the buffers or in the engine. -/
def Low (low : Nat) (sp vm : Word) (rs : List (Word × Nat)) : Prop :=
  ∀ r ∈ rs, (∃ off, r.1 = sp + word off ∧ off + r.2 ≤ low) ∨
    ∃ off, r.1 = vm + BitVec.ofNat 64 off ∧ off + r.2 ≤ 440

variable {low high rest top : Nat} {p : Permissions} {H : GoHeap} {I : Word → Prop}
  {sp o vm g : Word} {depth n k off cost : Nat} {start m heap : Memory} {rs : List (Word × Nat)}

/-- A write to the frame. -/
theorem Low.frame (fits : off + n ≤ low) : Low low sp vm [(sp + word off, n)] := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  exact .inl ⟨off, rfl, fits⟩

/-- A write to the engine. -/
theorem Low.engine (fits : off + n ≤ 440) : Low low sp vm [(vm + BitVec.ofNat 64 off, n)] :=
  fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact .inr ⟨off, rfl, fits⟩

namespace Block

/-- A new heap object is a table. -/
theorem fresh (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (inner : low ≤ top)
    (outer : high + rest ≤ top) (safe : Span (H.Safe sp m) vm 440) (read : Span p.readable o n)
    (write : Span p.writable o n) (free : ∀ i, i < n → ¬H.live m (o + word i))
    (live : ∀ i, i < n → H.live heap (o + word i)) (align : o.toNat % 8 = 0) :
    Block low high rest p H I sp vm depth o n heap where
  own := GoOwned.fresh (f.enter (d := depth) (top := low) le_rfl inner) read write free live
  align := align
  high := GoHeap.free_apart free ((f.slot (off := high) (k := rest) outer).mono fun _ s => s.live)
  engine := GoHeap.free_apart free (safe.mono fun _ s => s.live)

/-- A buffer of the frame is a table. -/
theorem buffer (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (apart : Span (StackArea.Off ⟨sp, depth, top⟩) vm 440) (inner : low ≤ off)
    (fits : off + n ≤ high) (outer : high + rest ≤ top) (small : top ≤ 4096)
    (even : off % 8 = 0) :
    Block low high rest p H I sp vm depth (sp + word off) n m where
  own := by
    have held := f.held
    have base := (held.base held.write).1
    have floor : H.floor + depth ≤ sp.toNat := held.deep
    dsimp only at base
    refine ⟨held.high held.read (by change _ ≤ top; omega), held.high held.write
      (by change _ ≤ top; omega), f.slot (by change _ ≤ top; omega), ?_,
      fun x mem => held.off_high (f.off x mem) (by change _ ≤ top; omega)⟩
    refine ⟨(held.high held.write (off := off) (n := n) (by change _ ≤ top; omega)).1,
      fun i hi => ?_⟩
    change depth + low ≤ (sp + word off + BitVec.ofNat 64 i - (sp - word depth)).toNat
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add,
      word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  align := by
    have lined : sp.toNat % 8 = 0 := f.aligned
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  high := Segwit.gap_disjoint (by omega) (by omega) (by omega)
  engine := f.held.apart apart (by change _ ≤ top; omega)

/-- The table lies outside the words below the buffers. -/
theorem below (b : Block low high rest p H I sp vm depth o n m)
    (f : GoFrame p H ⟨sp, depth, low⟩ g I start m) : DisjointRead o n sp low := by
  have := b.own.frame f (off := 0) (l := low) (show 0 + low ≤ low by omega)
  simpa [word] using this.flip

/-- The table stays one. -/
theorem spent (b : Block low high rest p H I sp vm depth o n m) (s : GoSpent H sp rs k m heap) :
    Block low high rest p H I sp vm depth o n heap := { b with own := s.owned b.own }

/-- The table lies outside the words below the buffers. -/
theorem clear_frame (b : Block low high rest p H I sp vm depth o n m)
    (f : GoFrame p H ⟨sp, depth, low⟩ g I start m) : Clear [(sp + word 0, low)] o n := by
  refine .single ?_
  simpa [word] using (b.below f).flip

/-- The table lies outside every word of the engine. -/
theorem clear_engine (b : Block low high rest p H I sp vm depth o n m) (fits : off + k ≤ 440) :
    Clear [(vm + BitVec.ofNat 64 off, k)] o n := .single (b.engine.field off k fits).flip

/-- Low ranges miss the table. -/
theorem clear_low (b : Block low high rest p H I sp vm depth o n m)
    (f : GoFrame p H ⟨sp, depth, low⟩ g I start m) (inner : Low low sp vm rs) : Clear rs o n := by
  intro r mem
  rcases inner r mem with ⟨off, at_, fits⟩ | ⟨off, at_, fits⟩ <;> rw [at_]
  · exact ((b.below f).field off _ fits).flip
  exact (b.engine.field off _ fits).flip

end Block

end BtcLean.Impl.ISA.Multisig
