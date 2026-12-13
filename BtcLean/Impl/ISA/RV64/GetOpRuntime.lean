import BtcLean.Impl.ISA.Core.HeapImage
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.WithCalls

/-!
  # The RV64 allocation interface for Core

  A caller supplies the response function and its two contracts.
  They apply only at the mapped entries reached from this call.
  Allocation must succeed and the old non-null allocation must be
  eligible for sized delete. Either helper may change private memory.

  Checked claims:
  * The reader and helpers remain mapped across calls preserving the
    live bytes outside the caller slots.
  * The allocation and deletion contracts yield external edges at
    the specified symbols with the two distinct return addresses.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

/-- The address of operator new at the reader's load bias. -/
abbrev newPC (base : Word) := base - coreRV64GetOpBase + coreRV64OperatorNewBase

/-- The address of sized delete at the reader's load bias. -/
abbrev deletePC (base : Word) := base - coreRV64GetOpBase + coreRV64SizedDeleteBase

/-- The code, links and local slots protected by the caller. -/
structure Links (live : Word → Prop) (base sp : Word) (m : Memory) : Prop where
  /-- The reader image remains available at the continuation. -/
  reader : Heap.Image live sp 16 m base coreRV64GetOp
  /-- The first call reaches the pinned allocation function. -/
  alloc : Heap.Image live sp 16 m (newPC base) coreRV64OperatorNew
  /-- The optional second call reaches the pinned deallocation function. -/
  release : Heap.Image live sp 16 m (deletePC base) coreRV64SizedDelete
  /-- The two caller saves survive both helpers. -/
  stack : Span live sp 16
  /-- The relocated reader begins at a halfword boundary. -/
  aligned : base &&& ~~~1 = base

/-- Only a response at one of the two loaded symbol entries may
replace a sequence of machine steps. -/
def HeapCall (base : Word) (respond : State → Option State) (s t : State) : Prop :=
  ((s.pc = newPC base ∧ Mapped (newPC base) coreRV64OperatorNew s.mem) ∨
   (s.pc = deletePC base ∧ Mapped (deletePC base) coreRV64SizedDelete s.mem)) ∧
    respond s = some t

/-- Returning from a helper preserves live bytes and the integer
registers required by the RV64 calling convention. -/
def Resumes (live : Word → Prop) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧
    (∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → t.regs j = s.regs j) ∧
    Keeps live s.mem t.mem

/-- A later sized delete of the original allocation returns normally
and preserves the new allocation as well as the caller's live bytes.
The initial state here is the response from the preceding operator new. -/
def Releases (respond : State → Option State) (live : Word → Prop)
    (base sp old : Word) (cap : Nat) (after : State) (ptr : Word) (n : Nat) : Prop :=
  ∀ s, Reaches after s → old ≠ 0 → s.pc = deletePC base →
    Mapped (deletePC base) coreRV64SizedDelete s.mem →
    s.regs 2 = sp → s.regs 1 = base + 370 →
    s.regs 10 = old → s.regs 11 = word cap →
    ∃ t, respond s = some t ∧ Resumes live s t ∧
      ∀ i, i < n → t.mem (ptr + word i) = s.mem (ptr + word i)

/-- A reached allocation request returns separate storage for the
requested length and supports release of the original buffer.
The runtime makes no claim about parsing or the reader result. -/
def Allocator (respond : State → Option State) (live readable writable : Word → Prop)
    (base sp old : Word) (cap : Nat) (start : State) : Prop :=
  ∀ s, Reaches start s → s.pc = newPC base →
    Mapped (newPC base) coreRV64OperatorNew s.mem →
    s.regs 2 = sp → s.regs 1 = base + 318 →
    ∀ n, cap < n → n < 2 ^ 31 → s.regs 10 = word n →
    ∃ t, respond s = some t ∧ Resumes live s t ∧
      Heap.Fresh live readable writable old cap (t.regs 10) n ∧
      Releases respond live base sp old cap t (t.regs 10) n

variable {live readable writable : Word → Prop} {base sp old ptr : Word} {cap n : Nat}
  {m out : Memory} {s start : State} {respond : State → Option State}

/-- Live code and spill slots survive a call and its surrounding stores. -/
theorem Links.after (links : Links live base sp m)
    (keep : Heap.Preserved live sp 16 m out) : Links live base sp out :=
  ⟨links.reader.after keep, links.alloc.after keep, links.release.after keep,
    links.stack, links.aligned⟩

/-- A reached, well-formed allocation request admits the external step
and returns to the reader with fresh storage of the requested size. -/
theorem Allocator.call (runtime : Allocator respond live readable writable base sp old cap start)
    (path : Reaches start s) (pc : s.pc = newPC base)
    (image : Mapped (newPC base) coreRV64OperatorNew s.mem)
    (stack : s.regs 2 = sp) (link : s.regs 1 = base + 318)
    (grow : cap < n) (bound : n < 2 ^ 31) (length : s.regs 10 = word n) :
    ∃ t, Through step (HeapCall base respond) start t ∧ Resumes live s t ∧
      t.pc = base + 318 ∧ Heap.Fresh live readable writable old cap (t.regs 10) n ∧
      Releases respond live base sp old cap t (t.regs 10) n := by
  obtain ⟨t, edge, kept, buffer, free⟩ := runtime s path pc image stack link n grow bound length
  exact ⟨t, (Through.native path).tail (.inr ⟨.inl ⟨pc, image⟩, edge⟩),
    kept, kept.1.trans link, buffer, free⟩

/-- A reached sized delete on the original buffer returns to the
correct continuation with the fresh allocation intact. -/
theorem Releases.call (release : Releases respond live base sp old cap start ptr n)
    (path : Reaches start s) (nonnull : old ≠ 0) (pc : s.pc = deletePC base)
    (image : Mapped (deletePC base) coreRV64SizedDelete s.mem)
    (stack : s.regs 2 = sp) (link : s.regs 1 = base + 370)
    (data : s.regs 10 = old) (length : s.regs 11 = word cap) :
    ∃ t, Through step (HeapCall base respond) start t ∧ Resumes live s t ∧
      t.pc = base + 370 ∧ ∀ i, i < n → t.mem (ptr + word i) = s.mem (ptr + word i) := by
  obtain ⟨t, edge, kept, bytes⟩ := release s path nonnull pc image stack link data length
  exact ⟨t, (Through.native path).tail (.inr ⟨.inr ⟨pc, image⟩, edge⟩),
    kept, kept.1.trans link, bytes⟩

end BtcLean.Impl.ISA.RV64.GetOp
