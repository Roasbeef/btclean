import BtcLean.Impl.ISA.X86.GetOpGrow
import BtcLean.Impl.ISA.X86.GetOpRelease

/-!
  # The complete x86-64 growth branch

  The caller supplies the two allocation contracts. Neither refers to
  the contents of the source range. The code copies those bytes before
  deleting any old allocation and updating the vector.

  Checked claims:
  * With a complete push larger than the old allocation, the reader
    reaches the cursor update with the new header and payload bytes.
  * Every live read outside the frame slots and vector header retains
    its value. Both helper calls must reach their pinned entry points.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

variable {live readable writable : Word → Prop} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old fs : Word} {cap n : Nat}
  {m : Memory} {op : UInt8}

/-- The new data come from the pre-call source bytes. The vector stores
follow the protected portion of the execution. -/
def Grown (live readable writable : Word → Prop) (base vec src old fs : Word) (w : Area)
    (m : Memory) (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.pc = base + 262 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    s.regs 14 = word op.toNat ∧ s.regs 15 = word n ∧ s.regs 13 = src ∧
    ∃ ptr out, Heap.Fresh live readable writable old cap ptr n ∧
      Heap.Preserved live (w.sp - 8) 24 m out ∧
      (∀ i, i < n → out (ptr + word i) = m (src + word i)) ∧
      s.mem = Output.install out vec ptr n

/-- The allocation, byte copy, optional deletion and three vector stores
reach the cursor update with the entire requested input range copied. -/
theorem growth (runtime : Allocator respond live readable writable base w.sp old cap start)
    (path : Reaches start s) (links : Links live base w.sp m)
    (selected : Selected base vec src old fs w m op n cap s)
    (header : Output.Header m vec old old (old + word cap)) (pos : readLE m w.iter 8 = src)
    (source : Span live src n) (hdr : Span live vec 24) (iter : Span live w.iter 8)
    (inputSafe : DisjointRead (w.sp - 8) 24 src n)
    (headerSafe : DisjointRead (w.sp - 8) 24 vec 24)
    (cursorSafe : DisjointRead (w.sp - 8) 24 w.iter 8)
    (textSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (separate : DisjointRead vec 24 w.iter 8)
    (large : cap < n) (bound : n < 2 ^ 31) :
    ∃ t, Through step (HeapCall base respond) start t ∧
      Grown live readable writable base vec src old fs w m op n cap t := by
  obtain ⟨t, ptr, u, trace, protectedReads, fresh, delete, copyPath, copy⟩ :=
    grow runtime path links selected source large bound
  obtain ⟨_, _, _, _, _, _, _, bytes⟩ := id copy
  have copied := protectedReads.copy fresh bytes
  have headerNow := header.after (out := u.mem) fun i hi =>
    copied _ _ (hdr.field i 8 hi) (headerSafe.field i 8 hi)
  obtain ⟨v, released, ready, frame, same⟩ :=
    releaseOld delete copyPath (links.after copied) copy fresh headerNow
  have preserved := copied.trans frame
  have cursor := (preserved _ _ iter cursorSafe).trans pos
  obtain ⟨last, updates, whereAt, written, held, segment, code, size, address⟩ :=
    install v ready (links.after preserved).reader.mapped textSafe separate cursor
  refine ⟨last, (trace.trans released).trans (Through.native updates),
    whereAt, held, segment, code, size, address, ptr, v.mem, fresh, preserved, ?_, written⟩
  intro i hi
  exact (same i hi).trans ((bytes.2 i hi).trans (protectedReads.byte source inputSafe hi))

end BtcLean.Impl.ISA.X86.GetOp
