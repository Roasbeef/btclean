import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.Spend.RowPass
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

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

/-- The addresses of one call. -/
structure Call where
  /-- The base of the 232-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The transaction. -/
  tx : Word

/-- The code of the copy and the entry of the allocation. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice)]

/-- The type descriptors of the four allocations. -/
def types : List (Word × Array (BitVec 8)) :=
  [(btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType),
    (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType),
    (btcdRV64TxInTypeBase, btcdRV64TxInType),
    (btcdRV64TxOutTypeBase, btcdRV64TxOutType)]

/-- What the four allocations take from the heap. -/
def cost (H : GoHeap) (m : Memory) (tx : Word) : Nat :=
  H.charge (8 * count m (tx + 8)) + H.charge (8 * count m (tx + 32)) +
    H.charge (96 * count m (tx + 8)) + H.charge (32 * count m (tx + 32))

/-- A byte that the call reads, or must leave alone. It lies outside the frame
and the argument slot. -/
structure Input (p : Permissions) (H : GoHeap) (c : Call) (m : Memory) (x : Word) : Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the frame and the argument slot. -/
  away : 248 ≤ (x - c.sp).toNat
  /-- An allocation leaves it alone. -/
  safe : H.Safe c.sp m x

/-- The state at the entry, with everything that the call relies on. -/
structure Entry (p : Permissions) (H : GoHeap) (c : Call) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64ShallowCopyTxBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 232
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The transaction argument. -/
  arg : s.regs 10 = c.tx
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The frame and the argument slot can be written. -/
  write : Span p.writable c.sp 248
  /-- They can be read. -/
  read : Span p.readable c.sp 248
  /-- They are in use, and an allocation leaves them alone. -/
  area : Span (H.Safe c.sp s.mem) c.sp 248
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → 248 ≤ (x - c.sp).toNat
  /-- The whole stack counts as in use. -/
  whole : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < c.sp.toNat → H.live s.mem x
  /-- The transaction can be read. -/
  tx : Spans (Input p H c s.mem) s.mem c.tx
  /-- Its parts are aligned. -/
  lined : Aligned s.mem c.tx
  /-- The stack bound of the goroutine can be read. -/
  guard : (c.thread + 16).toNat % 8 = 0 ∧ Span (Input p H c s.mem) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat < (c.sp + 128).toNat
  /-- The write barrier flag can be read and is off. -/
  barrier : Span (Input p H c s.mem) btcdRV64Barrier 4 ∧ readLE s.mem btcdRV64Barrier 4 = 0
  /-- The type descriptors are loaded. -/
  types : ∀ t ∈ types, Span (Input p H c s.mem) t.1 t.2.size ∧ Mapped t.1 t.2 s.mem
  /-- The code is executable and loaded. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size ∧ Span (H.Safe c.sp s.mem) t.1 t.2.size ∧
    Mapped t.1 t.2 s.mem
  /-- The heap has room for the copy. -/
  room : cost H s.mem c.tx ≤ H.room s.mem

/-- The addresses of a copy. -/
structure Blocks where
  /-- The table of input pointers. -/
  ins : Word
  /-- The table of output pointers. -/
  outs : Word
  /-- The input records. -/
  inRow : Word
  /-- The output records. -/
  outRow : Word

/-- The four ranges of a copy with the given numbers of inputs and outputs. -/
def Blocks.ranges (b : Blocks) (numIn numOut : Nat) : List (Word × Nat) :=
  [(b.ins, 8 * numIn), (b.outs, 8 * numOut), (b.inRow, 96 * numIn), (b.outRow, 32 * numOut)]

/-- The state after the return. -/
structure Reply (p : Permissions) (H : GoHeap) (c : Call) (m : Memory) (b : Blocks)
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

variable {p : Permissions} {H : GoHeap} {c : Call} {m : Memory} {b : Blocks} {t : State}

/-- The blocks of a copy in pairs. -/
theorem Reply.pairs (h : Reply p H c m b t) :
    DisjointRead b.inRow (96 * count m (c.tx + 8)) b.outRow (32 * count m (c.tx + 32)) ∧
    DisjointRead b.inRow (96 * count m (c.tx + 8)) b.ins (8 * count m (c.tx + 8)) ∧
    DisjointRead b.outRow (32 * count m (c.tx + 32)) b.ins (8 * count m (c.tx + 8)) ∧
    DisjointRead b.inRow (96 * count m (c.tx + 8)) b.outs (8 * count m (c.tx + 32)) ∧
    DisjointRead b.outRow (32 * count m (c.tx + 32)) b.outs (8 * count m (c.tx + 32)) := by
  have all := h.apart
  simp only [Blocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at all
  obtain ⟨⟨_, a, b⟩, ⟨c, d⟩, e, _⟩ := all
  exact ⟨e, a.flip, b.flip, c.flip, d.flip⟩

end BtcLean.Impl.ISA.RV64.Clone
