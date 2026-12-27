import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.X86.PayToHashEngine
import BtcLean.Impl.ISA.X86.PayToHashGetRun
import BtcLean.Impl.ISA.X86.PayToHashSetFull

/-!
  # The table of the stack during setStack on x86-64

  The table is the one of the caller until it is full. Then each new table takes
  its place.

  Checked claims:
  * The table stays in place across every step that spares it.
  * After a call of growslice the new table is one that the routine may write,
    and it holds the copies of the old rows.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.ScriptStack (read_moved)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

/-- What a longer table costs at most, with `rate` bytes for each new row. -/
def RowPrice (H : GoHeap) (rate : Nat) : Prop :=
  (∀ n cap, 1003 ≤ n → n + n / 4 ≤ cap → cap ≤ 2 * n → H.charge (24 * cap) ≤ (cap - n) * rate) ∧
    ∀ k, H.charge (24 * k) ≤ (k + 1) * rate

/-- The main stack has its table at `main` with room for `cap` items. The routine may write the
table: it is new since the memory `first`, or it is one of the records `rs`. -/
structure Tabled (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first : Memory)
    (rs : List (Word × Nat)) (vm main : Word) (cap : Nat) (m : Memory) : Prop where
  /-- The header of the stack. -/
  header : GoOwned p H a I (vm + 288) 24 m
  /-- Its address and its capacity. -/
  words : readLE m (vm + 288) 8 = main ∧ readLE m (vm + 304) 8 = word cap
  /-- The table. -/
  table : GoOwned p H a I main (24 * cap) m
  /-- The routine may write it. A new table is aligned. -/
  place : ((∀ x, x < 24 * cap → ¬H.live first (main + word x)) ∧ main.toNat % 8 = 0) ∨
    (main, 24 * cap) ∈ rs
  /-- The header is no part of it. -/
  apart : DisjointRead (vm + 288) 24 main (24 * cap)
  /-- It never gets shorter. -/
  large : 1003 ≤ cap

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
  {rs qs : List (Word × Nat)} {vm main new src : Word} {cap cost n i : Nat} {first m heap : Memory}

namespace Tabled

/-- A part of the header. -/
theorem part (h : Tabled p H a I first rs vm main cap m) (off : Nat) (fits : off + 8 ≤ 24) :
    GoOwned p H a I (vm + 288 + word off) 8 m := part_owned h.header off 8 fits

/-- Steps that spare the address and the capacity keep the table in place. -/
theorem after (h : Tabled p H a I first rs vm main cap m) (grown : H.Grown cost m heap)
    (one : readLE heap (vm + 288) 8 = readLE m (vm + 288) 8)
    (two : readLE heap (vm + 304) 8 = readLE m (vm + 304) 8) :
    Tabled p H a I first rs vm main cap heap :=
  { h with
    header := h.header.after grown
    words := ⟨one.trans h.words.1, two.trans h.words.2⟩
    table := h.table.after grown }

/-- The slots as the loop reads them. -/
theorem items (h : Tabled p H a I first rs vm main cap m) (small : cap < 2 ^ 31) :
    Items p H a I m vm main 0 cap := by
  have low : vm + 288 + word 0 = vm + 288 := BitVec.add_zero _
  have mid : vm + 288 + word 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + word 16 = vm + 304 := BitVec.add_assoc _ _ _
  have large := h.large
  have zero : main + word (24 * 0) = main := BitVec.add_zero _
  exact {
    table := ⟨low ▸ .owned (h.part 0 (by decide)), h.words.1⟩
    count := mid ▸ h.part 8 (by decide)
    limit := ⟨high ▸ .owned (h.part 16 (by decide)), h.words.2⟩
    room := by omega
    small := small
    slot := part_owned h.table (24 * 0) 24 (by omega)
    apart := by
      rw [zero, ← mid]
      have := (h.apart.flip.field 8 8 (by decide)).flip.field 0 24 (by omega)
      rwa [show main + BitVec.ofNat 64 0 = main from BitVec.add_zero _] at this }

end Tabled

/-- The rows of the old table are the first rows of the new one. -/
theorem _root_.BtcLean.Impl.ISA.X86.Retabled.row {old : Word}
    (h : Retabled p H old new n cap m heap) (lt : i < n) : Copied heap m new old i := by
  have part (off : Nat) (le : off + 8 ≤ 24) :
      readLE heap (new + word (24 * i) + word off) 8 =
        readLE m (old + word (24 * i) + word off) 8 := by
    refine read_moved fun j lt' => ?_
    have eq (b : Word) : b + word (24 * i) + word off + word j = b + word (24 * i + off + j) := by
      simp only [word, BitVec.ofNat_add, BitVec.add_assoc]
    rw [eq, eq]
    exact h.copied _ (by omega)
  have front := part 0 (by decide)
  rw [show ∀ b : Word, b + word 0 = b from BitVec.add_zero,
    show ∀ b : Word, b + word 0 = b from BitVec.add_zero] at front
  exact ⟨by simpa using front, part 8 (by decide), part 16 (by decide)⟩

/-- A new table that the routine has stored in the header. -/
theorem Tabled.renew (header : GoOwned p H a I (vm + 288) 24 m)
    (fresh : New p H new (24 * cap) first m) (own : GoOwned p H a I new (24 * cap) m)
    (lined : new.toNat % 8 = 0) (used : Span (H.live first) (vm + 288) 24) (large : 1003 ≤ cap)
    (grown : H.Grown cost m heap)
    (words : readLE heap (vm + 288) 8 = new ∧ readLE heap (vm + 304) 8 = word cap) :
    Tabled p H a I first rs vm new cap heap where
  header := header.after grown
  words := words
  table := own.after grown
  place := .inl ⟨fresh.free, lined⟩
  apart := (GoHeap.free_apart fresh.free used).flip
  large := large

end BtcLean.Impl.ISA.X86.PayToHash
