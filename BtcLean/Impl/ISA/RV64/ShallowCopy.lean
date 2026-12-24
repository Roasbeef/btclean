import BtcLean.Impl.ISA.RV64.CloneEntry
import BtcLean.Impl.ISA.Spend.CopyBlocks

/-!
  # The interface of RV64 shallowCopyTx

  btcd copies a transaction before it edits it for the legacy signature hash.
  The copy has its own tables and records but shares the script bytes. This
  module states the condition of one call and its result, at arbitrary
  addresses.

  Checked claims:
  * The four blocks of the copy are named, and any two do not overlap.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (rowAt)
open BtcLean.Impl.ISA.Spend.TxRead

/-- The state after the return. -/
structure Reply (p : Permissions) (H : GoHeap) (c : Call) (m : Memory) (b : Spend.CopyBlocks)
    (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 232
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The version. -/
  version : (t.regs 10).truncate 32 = (readLE m c.tx 8).truncate 32
  /-- The input slice. -/
  ins : t.regs 11 = b.ins ∧ t.regs 12 = word (count m (c.tx + 8)) ∧
    t.regs 13 = word (count m (c.tx + 8))
  /-- The output slice. -/
  outs : t.regs 14 = b.outs ∧ t.regs 15 = word (count m (c.tx + 32)) ∧
    t.regs 16 = word (count m (c.tx + 32))
  /-- The lock time. -/
  lockTime : (t.regs 17).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32
  /-- Each input pointer leads to its record. -/
  inSlot : ∀ j < count m (c.tx + 8), readLE t.mem (b.ins + word (8 * j)) 8 = rowAt b.inRow 96 j
  /-- Each output pointer leads to its record. -/
  outSlot : ∀ j < count m (c.tx + 32),
    readLE t.mem (b.outs + word (8 * j)) 8 = rowAt b.outRow 32 j
  /-- The input records are copied. -/
  input : ∀ j < count m (c.tx + 8), ∀ i < 96,
    t.mem (rowAt b.inRow 96 j + word i) = m (entry m (c.tx + 8) j + word i)
  /-- The output records are copied. -/
  output : ∀ j < count m (c.tx + 32), ∀ i < 32,
    t.mem (rowAt b.outRow 32 j + word i) = m (entry m (c.tx + 32) j + word i)
  /-- The blocks can be read. -/
  read : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)), Span p.readable r.1 r.2
  /-- They can be written. -/
  write : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)), Span p.writable r.1 r.2
  /-- They are aligned. -/
  lined : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)), r.1.toNat % 8 = 0
  /-- They were free. -/
  fresh : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)),
    ∀ i < r.2, ¬H.live m (r.1 + word i)
  /-- They are now in use. -/
  live : ∀ r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)),
    ∀ i < r.2, H.live t.mem (r.1 + word i)
  /-- Any two of them do not overlap. -/
  apart : (b.ranges (count m (c.tx + 8)) (count m (c.tx + 32))).Pairwise
    fun a b => DisjointRead a.1 a.2 b.1 b.2
  /-- Only the four blocks were taken from the heap. -/
  grown : H.Grown (cost H m c.tx) m t.mem
  /-- Safe bytes outside the frame and the argument slot are unchanged. This
  covers the caller's own link slot. -/
  kept : ∀ x, H.Safe c.sp m x → 232 ≤ (x - c.sp).toNat → 8 ≤ (x - (c.sp + 240)).toNat →
    t.mem x = m x

/-- The library runs every admitted call to such a return. -/
def Copies (p : Permissions) (lib : Library) (H : GoHeap) : Prop :=
  ∀ (c : Call) (s : State), Entry p H c s → Served p lib (fun t => ∃ b, Reply p H c s.mem b t) s

variable {p : Permissions} {H : GoHeap} {c : Call} {m : Memory} {b : Spend.CopyBlocks} {t : State}

/-- The blocks of a copy in pairs. -/
theorem Reply.pairs (h : Reply p H c m b t) :
    DisjointRead b.inRow (96 * count m (c.tx + 8)) b.outRow (32 * count m (c.tx + 32)) ∧
    DisjointRead b.inRow (96 * count m (c.tx + 8)) b.ins (8 * count m (c.tx + 8)) ∧
    DisjointRead b.outRow (32 * count m (c.tx + 32)) b.ins (8 * count m (c.tx + 8)) ∧
    DisjointRead b.inRow (96 * count m (c.tx + 8)) b.outs (8 * count m (c.tx + 32)) ∧
    DisjointRead b.outRow (32 * count m (c.tx + 32)) b.outs (8 * count m (c.tx + 32)) := by
  have all := h.apart
  simp only [Spend.CopyBlocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at all
  obtain ⟨⟨_, a, b⟩, ⟨c, d⟩, e, _⟩ := all
  exact ⟨e, a.flip, b.flip, c.flip, d.flip⟩

end BtcLean.Impl.ISA.RV64.Clone
