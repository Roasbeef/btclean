import BtcLean.Impl.ISA.RV64.GoTable
import BtcLean.Impl.ISA.RV64.ShallowCopy

/-!
  # The surroundings of one RV64 shallowCopyTx call

  Checked claims:
  * Writes to the frame, writes to new blocks and allocations keep all bytes
    that the call reads.
  * A new block lies apart from the frame, from the inputs and from every
    earlier block.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the steps of the call did to the memory since the entry. -/
structure Still (H : GoHeap) (c : Call) (spent : Nat) (m heap : Memory) : Prop where
  /-- At most this much was taken from the heap. -/
  grown : H.Grown spent m heap
  /-- Safe bytes outside the frame and the argument slot are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → 232 ≤ (x - c.sp).toNat → 8 ≤ (x - (c.sp + 240)).toNat →
    heap x = m x

/-- A block that the call allocated. -/
structure Block (p : Permissions) (H : GoHeap) (m heap : Memory) (a : Word) (n : Nat) : Prop where
  /-- It can be read. -/
  read : Span p.readable a n
  /-- It can be written. -/
  write : Span p.writable a n
  /-- It is aligned. -/
  lined : a.toNat % 8 = 0
  /-- It was free at the entry. -/
  fresh : ∀ i < n, ¬H.live m (a + word i)
  /-- It is in use now. -/
  live : ∀ i < n, H.live heap (a + word i)

/-- The frame without the caller's link slot, and the argument slot. -/
def Call.frame (c : Call) : List (Word × Nat) := [(c.sp, 232), (c.sp + 240, 8)]

/-- The frame and the argument slot hold the same bytes. -/
def Call.Same (c : Call) (heap out : Memory) : Prop :=
  ∀ i < 248, out (c.sp + word i) = heap (c.sp + word i)

variable {p : Permissions} {H : GoHeap} {c : Call} {m heap out : Memory} {spent more n k : Nat}
  {a b x : Word} {s : State}

/-- Nothing happened yet. -/
theorem Still.start : Still H c 0 m m := ⟨.refl, fun _ _ _ _ => rfl⟩

/-- An input byte is outside the frame and the argument slot. -/
theorem Input.off (h : Input p H c m x) :
    232 ≤ (x - c.sp).toNat ∧ 8 ≤ (x - (c.sp + 240)).toNat := by
  have away := h.away
  have bound := x.isLt
  have base := c.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at away ⊢
  omega

/-- An input byte keeps its value. -/
theorem Still.byte (still : Still H c spent m heap) (h : Input p H c m x) : heap x = m x :=
  still.kept x h.safe h.off.1 h.off.2

/-- A read of inputs keeps its value. -/
theorem Still.read (still : Still H c spent m heap) (h : Span (Input p H c m) a n) :
    readLE heap a n = readLE m a n := read_kept (fun _ => still.byte) h

/-- Two steps in a row. -/
theorem Still.trans (h : Still H c spent m heap) (k : Still H c more heap out) :
    Still H c (spent + more) m out where
  grown := h.grown.trans k.grown
  kept x safe low high := (k.kept x (safe.grown h.grown) low high).trans (h.kept x safe low high)

/-- A write to the frame. -/
theorem Still.stack (still : Still H c spent m heap)
    (records : ∀ x, H.records x → 248 ≤ (x - c.sp).toNat) (writes : Changes c.frame heap out) :
    Still H c spent m out where
  grown := still.grown.then fun x mine => writes x fun r mem => by
    have away := records x mine
    have bound := x.isLt
    have base := c.sp.isLt
    simp only [Call.frame, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;>
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at away ⊢ <;> omega
  kept x safe low high := (writes x fun r mem => by
    simp only [Call.frame, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact low
    exact high).trans (still.kept x safe low high)

/-- Writes to blocks that were free spare every byte that was in use. -/
theorem spare {rs : List (Word × Nat)} (fresh : ∀ r ∈ rs, ∀ i < r.2, ¬H.live m (r.1 + word i))
    (writes : Changes rs heap out) (used : H.live m x) : out x = heap x := by
  refine writes x fun r mem => ?_
  have gap := GoHeap.free_apart (H := H) (b := x) (k := 1) (fresh r mem)
    ⟨by have := x.isLt; omega, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using used⟩ 0 (by decide)
  simpa using gap

/-- A write to new blocks. -/
theorem Still.fill (still : Still H c spent m heap) {rs : List (Word × Nat)}
    (fresh : ∀ r ∈ rs, ∀ i < r.2, ¬H.live m (r.1 + word i))
    (writes : Changes rs heap out) : Still H c spent m out := by
  have spare {x : Word} := spare (x := x) fresh writes
  exact ⟨still.grown.then fun x mine => spare (H.self _ _ mine),
    fun x safe low high => (spare safe.live).trans (still.kept x safe low high)⟩

/-- An allocation. -/
theorem Still.alloc {cap : Nat} {t : State} (still : Still H c spent m s.mem)
    (stack : s.regs 2 = c.sp) (reply : SliceReply p H cap s t) :
    Still H c (spent + H.charge cap) m t.mem := by
  refine still.trans ⟨reply.grown, fun x safe _ _ => reply.kept x ?_⟩
  rw [stack]
  exact safe

/-- A block stays in use. -/
theorem Block.after (block : Block p H m heap a n) (live : ∀ x, H.live heap x → H.live out x) :
    Block p H m out a n :=
  { block with live := fun i hi => live _ (block.live i hi) }

/-- The buffer of an allocation. -/
theorem Block.new {cap : Nat} {t : State} (still : Still H c spent m s.mem)
    (reply : SliceReply p H cap s t) (lined : (t.regs 10).toNat % 8 = 0) :
    Block p H m t.mem (t.regs 10) cap :=
  ⟨reply.read, reply.write, lined, fun i hi used => reply.fresh i hi (still.grown.live _ used),
    reply.live⟩

/-- A later buffer lies apart from an earlier one. -/
theorem Block.apart {cap : Nat} {t : State} (block : Block p H m s.mem a n)
    (reply : SliceReply p H cap s t) : DisjointRead a n (t.regs 10) cap :=
  (GoHeap.free_apart reply.fresh ⟨block.read.1, block.live⟩).flip

/-- A block lies apart from everything that was in use at the entry. -/
theorem Block.clear (block : Block p H m heap a n) (used : Span (H.live m) b k) :
    DisjointRead a n b k := GoHeap.free_apart block.fresh used

/-- The facts of the entry that hold at every later point. -/
structure Site (p : Permissions) (H : GoHeap) (c : Call) (m heap : Memory) : Prop where
  /-- The code is loaded. -/
  code : ∀ t ∈ texts, Mapped t.1 t.2 heap
  /-- The descriptors are loaded. -/
  types : ∀ t ∈ types, Mapped t.1 t.2 heap
  /-- The write barrier is off. -/
  barrier : readLE heap btcdRV64Barrier 4 = 0

private theorem code_off (entry : Entry p H c s) {t : Word × Array (BitVec 8)} (mem : t ∈ texts)
    {i : Nat} (hi : i < t.2.size) : 232 ≤ (t.1 + word i - c.sp).toNat ∧
      8 ≤ (t.1 + word i - (c.sp + 240)).toNat := by
  have text := (entry.code t mem).1.2
  exact ⟨Deletion.codeApart (⟨by have := entry.write.1; omega,
    fun i hi => entry.write.2 i (by omega)⟩ : Span p.writable c.sp 232) text i hi,
    Deletion.codeApart (entry.write.field 240 8 (by decide)) text i hi⟩

/-- They survive every step. -/
theorem Entry.site (entry : Entry p H c s) (still : Still H c spent s.mem heap) :
    Site p H c s.mem heap where
  code t mem i hi := by
    obtain ⟨_, safe, image⟩ := entry.code t mem
    obtain ⟨low, high⟩ := code_off entry mem hi
    exact (still.kept _ (safe.2 i hi) low high).trans (image i hi)
  types t mem i hi := by
    obtain ⟨input, image⟩ := entry.types t mem
    exact (still.byte (input.2 i hi)).trans (image i hi)
  barrier := (still.read entry.barrier.1).trans entry.barrier.2

/-- The frame stays among the bytes that an allocation leaves alone. -/
theorem Entry.held (entry : Entry p H c s) {i : Nat} (hi : i < 248)
    (still : Still H c spent s.mem heap) : H.Safe c.sp heap (c.sp + word i) :=
  (entry.area.2 i hi).grown still.grown

end BtcLean.Impl.ISA.RV64.Clone
