import BtcLean.Impl.ISA.Core.HeapImage
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.WithCalls

/-!
  # The x86-64 allocation interface for Core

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

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The address of operator new at the reader's load bias. -/
abbrev newPC (base : Word) := base - coreAMD64GetOpBase + coreAMD64OperatorNewBase

/-- The address of sized delete at the reader's load bias. -/
abbrev deletePC (base : Word) := base - coreAMD64GetOpBase + coreAMD64SizedDeleteBase

/-- The code, links and local slots protected by the caller. -/
structure Links (live : Word → Prop) (base sp : Word) (m : Memory) : Prop where
  /-- The reader image remains available at the continuation. -/
  reader : Heap.Image live (sp - 8) 24 m base coreAMD64GetOp
  /-- The first call reaches the pinned allocation function. -/
  alloc : Heap.Image live (sp - 8) 24 m (newPC base) coreAMD64OperatorNew
  /-- The optional second call reaches the pinned deallocation function. -/
  release : Heap.Image live (sp - 8) 24 m (deletePC base) coreAMD64SizedDelete
  /-- The return slot and two caller saves are separate from the new buffer. -/
  slots : Span live (sp - 8) 24

/-- Only a response at one of the two loaded symbol entries may
replace a sequence of machine steps. -/
def HeapCall (base : Word) (respond : State → Option State) (s t : State) : Prop :=
  ((s.pc = newPC base ∧ Mapped (newPC base) coreAMD64OperatorNew s.mem) ∨
   (s.pc = deletePC base ∧ Mapped (deletePC base) coreAMD64SizedDelete s.mem)) ∧
    respond s = some t

/-- Returning from a helper preserves live bytes and the integer
registers required by the x86-64 calling convention. -/
def Resumes (live : Word → Prop) (s t : State) : Prop :=
  t.pc = readLE s.mem (s.regs 4) 8 ∧ t.regs 4 = s.regs 4 + 8 ∧ t.fsBase = s.fsBase ∧
    (∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j) ∧
    Keeps live s.mem t.mem

/-- A later sized delete of the original allocation returns normally
and preserves the new allocation as well as the caller's live bytes.
The initial state here is the response from the preceding operator new. -/
def Releases (respond : State → Option State) (live : Word → Prop)
    (base sp old : Word) (cap : Nat) (after : State) (ptr : Word) (n : Nat) : Prop :=
  ∀ s, Reaches after s → old ≠ 0 → s.pc = deletePC base →
    Mapped (deletePC base) coreAMD64SizedDelete s.mem →
    s.regs 4 = sp - 8 → readLE s.mem (s.regs 4) 8 = base + 479 →
    s.regs 7 = old → s.regs 6 = word cap →
    ∃ t, respond s = some t ∧ Resumes live s t ∧
      ∀ i, i < n → t.mem (ptr + word i) = s.mem (ptr + word i)

/-- A reached allocation request returns separate storage for the
requested length and supports release of the original buffer.
The runtime makes no claim about parsing or the reader result. -/
def Allocator (respond : State → Option State) (live readable writable : Word → Prop)
    (base sp old : Word) (cap : Nat) (start : State) : Prop :=
  ∀ s, Reaches start s → s.pc = newPC base →
    Mapped (newPC base) coreAMD64OperatorNew s.mem →
    s.regs 4 = sp - 8 → readLE s.mem (s.regs 4) 8 = base + 409 →
    ∀ n, cap < n → n < 2 ^ 31 → s.regs 7 = word n →
    ∃ t, respond s = some t ∧ Resumes live s t ∧
      Heap.Fresh live readable writable old cap (t.regs 0) n ∧
      Releases respond live base sp old cap t (t.regs 0) n

variable {live readable writable : Word → Prop} {base sp old ptr : Word} {cap n : Nat}
  {m out : Memory} {s start : State} {respond : State → Option State}

/-- Live code and spill slots survive a call and its surrounding stores. -/
theorem Links.after (links : Links live base sp m)
    (keep : Heap.Preserved live (sp - 8) 24 m out) : Links live base sp out :=
  ⟨links.reader.after keep, links.alloc.after keep, links.release.after keep,
    links.slots⟩

/-- Both spills occupy live bytes immediately above the return slot. -/
theorem Links.stack (links : Links live base sp m) : Span live sp 16 := by
  have h := links.slots.field 8 16 (by decide)
  rw [show sp - 8 + BitVec.ofNat 64 8 = sp from BitVec.sub_add_cancel _ _] at h
  exact h

/-- A reached, well-formed allocation request admits the external step
and returns to the reader with fresh storage of the requested size. -/
theorem Allocator.call (runtime : Allocator respond live readable writable base sp old cap start)
    (path : Reaches start s) (pc : s.pc = newPC base)
    (image : Mapped (newPC base) coreAMD64OperatorNew s.mem)
    (stack : s.regs 4 = sp - 8) (link : readLE s.mem (s.regs 4) 8 = base + 409)
    (grow : cap < n) (bound : n < 2 ^ 31) (length : s.regs 7 = word n) :
    ∃ t, Through step (HeapCall base respond) start t ∧ Resumes live s t ∧
      t.pc = base + 409 ∧ Heap.Fresh live readable writable old cap (t.regs 0) n ∧
      Releases respond live base sp old cap t (t.regs 0) n := by
  obtain ⟨t, edge, kept, buffer, free⟩ := runtime s path pc image stack link n grow bound length
  exact ⟨t, (Through.native path).tail (.inr ⟨.inl ⟨pc, image⟩, edge⟩),
    kept, kept.1.trans link, buffer, free⟩

/-- A reached sized delete on the original buffer returns to the
correct continuation with the fresh allocation intact. -/
theorem Releases.call (release : Releases respond live base sp old cap start ptr n)
    (path : Reaches start s) (nonnull : old ≠ 0) (pc : s.pc = deletePC base)
    (image : Mapped (deletePC base) coreAMD64SizedDelete s.mem)
    (stack : s.regs 4 = sp - 8) (link : readLE s.mem (s.regs 4) 8 = base + 479)
    (data : s.regs 7 = old) (length : s.regs 6 = word cap) :
    ∃ t, Through step (HeapCall base respond) start t ∧ Resumes live s t ∧
      t.pc = base + 479 ∧ ∀ i, i < n → t.mem (ptr + word i) = s.mem (ptr + word i) := by
  obtain ⟨t, edge, kept, bytes⟩ := release s path nonnull pc image stack link data length
  exact ⟨t, (Through.native path).tail (.inr ⟨.inr ⟨pc, image⟩, edge⟩),
    kept, kept.1.trans link, bytes⟩

end BtcLean.Impl.ISA.X86.GetOp
