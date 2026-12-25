import BtcLean.Impl.ISA.RV64.MultisigPaused

/-!
  # The tables of btcd's RV64 opcodeCheckMultiSig

  The opcode keeps the keys and the signatures in two tables. A short table
  lies in a buffer of the frame at an offset from 520 to 576. A long table is a
  heap object. Either way the table is aligned and lies outside the words of
  the frame, the inputs and the engine.

  Checked claims:
  * A fresh heap object is such a table.
  * Each buffer of the frame is such a table.
  * Stores to the words of the frame and calls keep the contents.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A table of `n` bytes at `o`. -/
structure Block (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp vm : Word) (depth : Nat)
    (o : Word) (n : Nat) (m : Memory) : Prop where
  /-- The opcode owns the table. -/
  own : GoOwned p H ⟨sp, depth, 520⟩ I o n m
  /-- It is aligned. -/
  align : o.toNat % 8 = 0
  /-- It lies outside the words above the buffers. -/
  high : DisjointRead o n (sp + word 576) 72
  /-- It lies outside the engine. -/
  engine : DisjointRead o n vm 440

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp o vm : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e d ops cost n k off : Nat}
  {flags : Script.Flags} {script : List UInt8} {start m heap : Memory} {l : List (Nat × Word)}
  {rs : List (Word × Nat)}

/-- The part of the stack area below the buffers. -/
theorem Paused.lower (h : Paused p H I sp depth c start d ops cost l m) :
    GoFrame p H ⟨sp, depth, 520⟩ c.thread I start m :=
  h.frame.enter (d := depth) (top := 520) le_rfl
    (show 520 ≤ 648 by decide)

/-- The table lies outside the words below the buffers. -/
theorem Block.low (b : Block p H I sp vm depth o n m)
    (h : Paused p H I sp depth c start d ops cost l m) : DisjointRead o n sp 520 := by
  have := b.own.frame h.lower (off := 0) (l := 520) (show 520 ≤ 520 from le_rfl)
  simpa [word] using this.flip

/-- The table stays one. -/
theorem Block.spent (b : Block p H I sp vm depth o n m) (s : GoSpent H sp rs k m heap) :
    Block p H I sp vm depth o n heap := { b with own := s.owned b.own }

/-- A new heap object is a table. -/
theorem Paused.fresh (h : Paused p H I sp depth c start d ops cost l m)
    (read : Span p.readable o n) (write : Span p.writable o n)
    (free : ∀ i, i < n → ¬H.live m (o + word i))
    (live : ∀ i, i < n → H.live heap (o + word i)) (align : o.toNat % 8 = 0) :
    Block p H I sp c.vm depth o n heap where
  own := GoOwned.fresh h.lower read write free live
  align := align
  high := GoHeap.free_apart free ((h.frame.slot (off := 576) (k := 72)
    (show 576 + 72 ≤ 648 by decide)).mono fun _ safe => safe.live)
  engine := GoHeap.free_apart free (h.engine.mono fun _ safe => safe.live)

/-- A buffer of the frame is a table. -/
theorem Paused.buffer (h : Paused p H I sp depth c start d ops cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (low : 520 ≤ off)
    (fits : off + n ≤ 576) (even : off % 8 = 0) :
    Block p H I sp c.vm depth (sp + word off) n m where
  own := by
    have held := h.frame.held
    have base := (held.base held.write).1
    have floor : H.floor + depth ≤ sp.toNat := held.deep
    dsimp only at base
    refine ⟨held.high held.read (by change _ ≤ 648; omega), held.high held.write
      (by change _ ≤ 648; omega), h.frame.slot (by change _ ≤ 648; omega), ?_,
      fun x mem => held.off_high (h.frame.off x mem) (by change _ ≤ 648; omega)⟩
    refine ⟨(held.high held.write (off := off) (n := n) (by change _ ≤ 648; omega)).1,
      fun i hi => ?_⟩
    change depth + 520 ≤ (sp + word off + BitVec.ofNat 64 i - (sp - word depth)).toNat
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add,
      word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  align := by
    have lined : sp.toNat % 8 = 0 := h.frame.aligned
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  high := Segwit.gap_disjoint (by omega) (by omega) (by decide)
  engine := h.frame.held.apart frame.engine (by change _ ≤ 648; omega)

/-- The runtime has allocated a table. -/
theorem Paused.allocated (h : Paused p H I sp depth c start d ops cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (inner : FrameWords.Inner l 8 648 = true)
    (grown : H.Grown k m heap) (kept : ∀ x, H.Safe sp m x → heap x = m x) :
    Paused p H I sp depth c start d ops (cost + k) l heap ∧ GoSpent H sp [] k m heap := by
  have s : GoSpent H sp [] k m heap := ⟨grown, fun x safe _ => kept x safe⟩
  have none (P : Word × Nat → Prop) : ∀ r ∈ ([] : List (Word × Nat)), P r := fun _ no => by
    cases no
  exact ⟨h.call (n := 0) (rs := []) frame (s.wider (by simp) le_rfl) inner (by decide)
    (none _) (fun _ _ => none _) (none _), s⟩

/-- The words of the list lie outside the buffers. -/
def Above (l : List (Nat × Word)) : Bool :=
  l.all fun r => Nat.ble (r.1 + 8) 520 || Nat.ble 576 r.1 && Nat.ble (r.1 + 8) 648

/-- The table lies outside the words below the buffers. -/
theorem Block.clear_frame (b : Block p H I sp vm depth o n m)
    (h : Paused p H I sp depth c start d ops cost l m) : Clear [(sp + word 0, 520)] o n := by
  refine .single ?_
  simpa [word] using (b.low h).flip

/-- The table lies outside every word of the engine. -/
theorem Block.clear_engine (b : Block p H I sp vm depth o n m) (fits : off + k ≤ 440) :
    Clear [(vm + BitVec.ofNat 64 off, k)] o n := .single (b.engine.field off k fits).flip

/-- A write to the table keeps the facts between two steps. -/
theorem Paused.stored (h : Paused p H I sp depth c start d ops cost l m)
    (b : Block p H I sp c.vm depth o n m) (writes : Changes [(o, n)] m heap)
    (above : Above l = true) :
    Paused p H I sp depth c start d ops cost l heap ∧ GoSpent H sp [(o, n)] 0 m heap := by
  have s : GoSpent H sp [(o, n)] 0 m heap :=
    GoSpent.store (a := ⟨sp, depth, 520⟩) b.own (.head _) writes
  simp only [Above, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at above
  have spare : ∀ x, I x → Outside [(o, n)] x := fun x mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact b.own.apart x mem
  have words : FrameWords heap sp l := fun r mem => by
    refine (writes.read (.single ?_)).trans (h.words r mem)
    rcases above r mem with small | ⟨big, fits⟩
    · exact (b.low h).field r.1 8 small
    have := b.high.field (r.1 - 576) 8 (by omega)
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' big] at this
    exact this
  have done := h.spent s spare words
    ((writes.read (.single (b.engine.field 296 8 (by decide)))).trans h.items)
    ((writes.read (.single (b.engine.field 376 8 (by decide)))).trans h.count)
  rw [Nat.add_zero] at done
  exact ⟨done, s⟩

end BtcLean.Impl.ISA.RV64.Multisig
