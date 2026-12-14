import BtcLean.Impl.ISA.X86.GetOpCheckedGrow
import BtcLean.Impl.ISA.X86.GetOpCheckedRelease

/-!
  # Checked x86-64 growth in the token reader

  The caller supplies the two allocation contracts. Neither refers to
  the contents of the source range. The code copies those bytes before
  deleting any old allocation and updating the vector.

  Checked claims:
  * With a complete push larger than the old allocation, the reader
    reaches the cursor update with the new header and payload bytes.
  * Every live read outside the frame slots and vector header retains
    its value. Both helper calls must reach their pinned entry points.
  * The checked trace uses the same fresh pointer through both calls.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span Permissions)

set_option maxRecDepth 8192

variable {live : Word → Prop} {p : Permissions} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old fs : Word} {cap n : Nat}
  {m : Memory} {op : UInt8}

/-- The allocation response supplies the exact pointer used in the copy
and in the preservation contract of any sized delete. -/
def ViaGrowth (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (base sp old : Word) (cap : Nat) (ptr : Word) (n : Nat) (s t : State) : Prop :=
  (sp - 8).toNat % 16 = 8 ∧ ∃ back,
    Eval.Numeric.ViaNew p live respond (newPC base) (base + 409) (sp - 8) (word n) ptr s back ∧
    ViaRelease p live respond base sp old cap ptr n back t

/-- Appending checked steps preserves the exact allocation and release path. -/
theorem ViaGrowth.append {sp ptr : Word} {t u : State}
    (path : ViaGrowth p live respond base sp old cap ptr n s t)
    (rest : CheckedTrace p t u) : ViaGrowth p live respond base sp old cap ptr n s u := by
  obtain ⟨aligned, back, alloc, release⟩ := path
  exact ⟨aligned, back, alloc, release.append rest⟩

/-- The new data come from the pre-call source bytes. The vector stores
follow the protected portion of the execution. -/
def GrownAt (p : Permissions) (live : Word → Prop) (base vec src old ptr fs : Word) (w : Area)
    (m : Memory) (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.pc = base + 262 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    s.regs 14 = word op.toNat ∧ s.regs 15 = word n ∧ s.regs 13 = src ∧
    ∃ out, Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) old cap ptr n ∧
      Heap.Preserved live (w.sp - 8) 24 m out ∧
      (∀ i, i < n → out (ptr + word i) = m (src + word i)) ∧
      s.mem = Output.install out vec ptr n

/-- The allocation, byte copy, optional deletion and three vector stores
reach the cursor update with the entire requested input range copied. -/
theorem checkedGrowth
    (runtime : Allocator respond live (UserPermit p.readable) (UserPermit p.writable)
      base w.sp old cap start)
    (path : CheckedTrace p start s) (links : Links live base w.sp m)
    (access : BufferAccess p base w.sp vec)
    (read : UserSpan p.readable src n) (cursorRead : UserSpan p.readable w.iter 8)
    (selected : Selected base vec src old fs w m op n cap s)
    (header : Output.Header m vec old old (old + word cap)) (pos : readLE m w.iter 8 = src)
    (source : Span live src n) (hdr : Span live vec 24) (iter : Span live w.iter 8)
    (inputSafe : DisjointRead (w.sp - 8) 24 src n)
    (headerSafe : DisjointRead (w.sp - 8) 24 vec 24)
    (cursorSafe : DisjointRead (w.sp - 8) 24 w.iter 8)
    (textSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (separate : DisjointRead vec 24 w.iter 8)
    (large : cap < n) (bound : n < 2 ^ 31) :
    ∃ t ptr, ViaGrowth p live respond base w.sp old cap ptr n start t ∧
      GrownAt p live base vec src old ptr fs w m op n cap t := by
  obtain ⟨t, ptr, u, trace, protectedReads, fresh, delete, copyPath, copy⟩ :=
    checkedGrow runtime path links access read selected source large bound
  obtain ⟨_, _, _, _, _, _, _, bytes⟩ := id copy
  have copied := protectedReads.copy fresh bytes
  have headerNow := header.after (out := u.mem) fun i hi =>
    copied _ _ (hdr.field i 8 hi) (headerSafe.field i 8 hi)
  obtain ⟨v, released, ready, frame, same⟩ :=
    checkedReleaseOld delete copyPath (links.after copied) access copy fresh headerNow
  have preserved := copied.trans frame
  have cursor := (preserved _ _ iter cursorSafe).trans pos
  obtain ⟨_, last, updates, whereAt, written, held, segment, code, size, address⟩ :=
    installWithAccess (mode := some p) (Need.some.mpr access.text)
      (Need.some.mpr ⟨cursorRead, access.header.2⟩) v ready
      (links.after preserved).reader.mapped textSafe separate cursor
  refine ⟨last, ptr, ⟨access.aligned, t, trace, released.append updates⟩,
    whereAt, held, segment, code, size, address, v.mem, fresh, preserved, ?_, written⟩
  intro i hi
  exact (same i hi).trans ((bytes.2 i hi).trans (protectedReads.byte source inputSafe hi))

end BtcLean.Impl.ISA.X86.GetOp
