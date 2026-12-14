import BtcLean.Impl.ISA.X86.StackCopyAlloc

/-!
  # The checked bulk copy on x86-64

  The helper spills the length at offset 16 before pushing the link.
  The resolved library copies the bytes into the new allocation.
  At the continuation the linked code reloads the original length.

  Checked claims:
  * The copy reaches the resolved address with the exact source,
    destination and length and returns to the common continuation.
  * All earlier live reads outside the argument slots survive.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


open BtcLean.Impl.ISA.SpendImages

/-- A copy into any selected slot keeps the previous stack iterators,
insertion slot, new base pointer and payload bytes. -/
def CopiedAt (live : Word → Prop) (base beginPtr : Word) (count : Nat)
    (array sp fs fresh buf ptr : Word) (n : Nat) (r : Nat → Word)
    (m : Memory) (t : State) : Prop :=
  t.pc = base + 280 ∧ t.fsBase = fs ∧
  CopiedRegs r t.regs beginPtr count array sp fresh ptr n ∧
  Heap.Preserved live sp 24 m t.mem ∧
    ∀ i, i < n → t.mem (ptr + word i) = m (buf + word i)

/-- Both copy paths establish the same continuation, byte equality
and preservation of the live reads outside the two argument slots. -/
def Copied (live : Word → Prop) (base sp fs fresh buf ptr : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 280 ∧ t.fsBase = fs ∧ AtEnd r t.regs sp fresh ptr n ∧
  Heap.Preserved live sp 24 m t.mem ∧
    ∀ i, i < n → t.mem (ptr + word i) = m (buf + word i)

private theorem pushed_frame (m : Memory) (sp base : Word) (n : Nat) :
    Framed m (pushed m sp base n) sp 24 := by
  intro a k gap
  unfold pushed
  rw [(Output.narrow gap (by decide : 8 ≤ 24)).read_store,
    (gap.storeField 16 8 (by decide)).read_store]

/-- The linked import and jump slot remain available across the
current private frame writes and protected runtime responses. -/
theorem resolvedAfter (h : Memmove.Resolved p bias fn m)
    (code : Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size)
    (gap : DisjointRead sp 112 (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size)
    (slot : Span live (bias + coreAMD64MemmoveSlot) 8)
    (safe : DisjointRead sp 112 (bias + coreAMD64MemmoveSlot) 8)
    (kept : Heap.Preserved live sp 112 m out) : Memmove.Resolved p bias fn out :=
  ⟨kept.mapped code gap h.1, h.2.1, h.2.2.1,
    (kept _ _ slot safe).trans h.2.2.2.1, h.2.2.2.2⟩

/-- The call reaches the resolved slot and copies the requested
bytes. The checked reload reaches the common publication block. -/
theorem bulkCopyAt {beginPtr array : Word} {count : Nat}
    (mapped : Mapped (bias + coreAMD64StackCopyBase) coreAMD64StackCopy m)
    (ready : ReadyAt r regs beginPtr count array sp fresh ptr buf n)
    (entry : UserSpan p.executable (bias + coreAMD64StackCopyBase) coreAMD64StackCopy.size)
    (read : UserSpan p.readable sp 112) (write : UserSpan p.writable sp 112)
    (align : sp.toNat % 16 = 8) (frame : Span live sp 120)
    (code : Span live (bias + coreAMD64StackCopyBase) coreAMD64StackCopy.size)
    (src : Span live buf n) (source : UserSpan p.readable buf n) (gap : DisjointRead sp 112 buf n)
    (alloc : DataAllocation live p ptr n) (bulk : 1 < n) (bound : n ≤ 520)
    (loaded : Memmove.Resolved p bias fn (pushed m sp (bias + coreAMD64StackCopyBase) n))
    (runtime : Memmove.Runtime p live fn response) :
    ∃ t, ViaCopy p live response (bias + coreAMD64StackCopyBase) fn sp buf ptr n
        ⟨(bias + coreAMD64StackCopyBase) + 259, regs, f, m, fs⟩ t ∧
      CopiedAt live (bias + coreAMD64StackCopyBase) beginPtr count array sp fs fresh
        buf ptr n r m t := by
  have low : ((bias + coreAMD64StackCopyBase) + -7766048).toNat < 2 ^ 47 := by
    rw [Memmove.copy_address]
    have first := (loaded.2.1.2 0 (by decide +kernel)).1
    rwa [show BitVec.ofNat 64 0 = 0 from rfl, addZero] at first
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, path, dest, seg, top, dst, arg, len, held, state⟩ :=
    callCopyAt (f := f) (fs := fs) mapped ready write low entry
  dsimp only at dest seg top dst arg len held state
  rw [Memmove.copy_address] at dest
  subst pc thread mem
  have link : readLE (pushed m sp (bias + coreAMD64StackCopyBase) n) sp 8 =
      bias + coreAMD64StackCopyBase + 272 := Scan.read_eight ..
  have slot : UserSpan p.readable sp 8 := by simpa using read.field 0 8 (by decide)
  have owned : Span live sp 8 := by simpa using frame.field 0 8 (by decide)
  have valid : ((bias + coreAMD64StackCopyBase) + 272).toNat < 2 ^ 47 :=
    (entry.2 272 (by decide +kernel)).1
  obtain ⟨⟨back, rt, ff, out, tls⟩, via, moved⟩ :=
    Memmove.invoke (r := rs) (f := flags) (fs := fs) loaded runtime (by rw [top]; exact align)
      (by rw [top]; exact slot) (by rw [top]; exact owned) (by rw [top, link]; exact valid) len
      bulk bound (by rw [arg]; exact source) (by rw [arg]; exact src)
      (by rw [dst]; exact alloc.2.1) (by rw [dst]; exact alloc.1.2.2)
  obtain ⟨⟨ret, stack, segment, saved, keep⟩, value, copied⟩ := moved
  dsimp only at ret stack segment saved keep value copied
  rw [top, link] at ret
  rw [top] at stack
  rw [dst] at value
  subst back tls
  have after : AcquiredAt r rt beginPtr count array fresh := by
    simp (disch := decide) only [AcquiredAt, saved]
    exact held
  have length : readLE out (sp + 16#64) 8 = word n := by
    rw [keep.read (frame.field 16 8 (by decide))]
    have sep : DisjointRead sp 8 (sp + 16#64) 8 := by
      simpa using (show DisjointRead (sp + 0#64) 8 (sp + 16#64) 8 from
        DisjointRead.atOffsets sp (by decide))
    unfold pushed
    rw [sep.read_store, Scan.read_eight]
  have image := keep.mapped code (Eval.preserve path mapped entry)
  obtain ⟨_, t, run, pc, thread, done, same⟩ :=
    resumeCopyAt (f := ff) (fs := fs) image after stack value length read entry
  refine ⟨t, ?_, pc, thread, done, ?_, ?_⟩
  · rw [ViaCopy, ite_eq_right (by omega)]
    rw [top, link, arg, dst] at via
    exact ⟨_, via.prepend path, run⟩
  · rw [same]
    exact (Heap.of_framed (pushed_frame m sp (bias + coreAMD64StackCopyBase) n)).respond keep
  · intro i hi
    rw [same]
    rw [arg, dst] at copied
    exact (copied i hi).trans ((pushed_frame m sp (bias + coreAMD64StackCopyBase) n).byte
      (Output.narrow gap (by decide)) hi)

/-- For the first insertion the allocation starts at the selected slot. -/
theorem bulkCopy (mapped : Mapped (bias + coreAMD64StackCopyBase) coreAMD64StackCopy m)
    (ready : Ready r regs sp fresh ptr buf n)
    (entry : UserSpan p.executable (bias + coreAMD64StackCopyBase) coreAMD64StackCopy.size)
    (read : UserSpan p.readable sp 112) (write : UserSpan p.writable sp 112)
    (align : sp.toNat % 16 = 8) (frame : Span live sp 120)
    (code : Span live (bias + coreAMD64StackCopyBase) coreAMD64StackCopy.size)
    (src : Span live buf n) (source : UserSpan p.readable buf n) (gap : DisjointRead sp 112 buf n)
    (alloc : DataAllocation live p ptr n) (bulk : 1 < n) (bound : n ≤ 520)
    (loaded : Memmove.Resolved p bias fn (pushed m sp (bias + coreAMD64StackCopyBase) n))
    (runtime : Memmove.Runtime p live fn response) :
    ∃ t, ViaCopy p live response (bias + coreAMD64StackCopyBase) fn sp buf ptr n
        ⟨(bias + coreAMD64StackCopyBase) + 259, regs, f, m, fs⟩ t ∧
      Copied live (bias + coreAMD64StackCopyBase) sp fs fresh buf ptr n r m t :=
  bulkCopyAt (beginPtr := 0) (count := 0) (array := fresh) mapped ready entry read write
    align frame code src source gap alloc bulk bound loaded runtime

end BtcLean.Impl.ISA.X86.StackCopy
