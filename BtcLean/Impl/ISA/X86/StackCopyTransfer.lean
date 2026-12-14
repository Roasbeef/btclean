import BtcLean.Impl.ISA.X86.StackCopyPrepare

/-!
  # Two byte copy paths in the x86-64 stack constructor

  Both paths finish at the instruction that advances the end pointer.
  The library call spills the length. The inline path reads one byte
  and stores only that byte.

  Checked claims:
  * A one-byte source reaches the common continuation without a call.
  * Longer inputs reach the linked import with the actual copy arguments.
  * The return path reloads the length and the destination pointer.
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


/-- Both copy paths retain the original range and the insertion
slot with the pointer and length needed to advance the end. -/
def CopiedRegs (r regs : Nat → Word) (beginPtr : Word) (count : Nat)
    (array sp fresh ptr : Word) (n : Nat) : Prop :=
  AcquiredAt r regs beginPtr count array fresh ∧ regs 4 = sp + 8 ∧
    regs 1 = ptr ∧ regs 2 = word n

/-- The continuation can publish the new end and the stack header. -/
def AtEnd (r regs : Nat → Word) (sp fresh ptr : Word) (n : Nat) : Prop :=
  Acquired r regs fresh ∧ regs 4 = sp + 8 ∧ regs 1 = ptr ∧ regs 2 = word n

/-- The inline path transfers exactly one source byte to the fresh destination. -/
theorem inlineByteAt {beginPtr array : Word} {count : Nat}
    (mapped : Mapped base coreAMD64StackCopy m)
    (ready : ReadyAt r regs beginPtr count array sp fresh ptr buf 1)
    (source : UserSpan p.readable buf 1) (dest : UserSpan p.writable ptr 1)
    (apart : DisjointRead ptr 1 buf 1)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 568, regs, .compare true (word 1) 1, m, fs⟩ (fun t =>
      t.pc = base + 280 ∧ t.fsBase = fs ∧
      CopiedRegs r t.regs beginPtr count array sp fresh ptr 1 ∧
      Copy.Prefix m t.mem buf ptr 1 1) := by
  obtain ⟨held, top, reg, src, size⟩ := ready
  x86_block mapped
  x86_block mapped
  simp only [src, reg, zeroAdd, addZero]
  refine ⟨source, dest, ?_⟩
  have a := Eval.mapStore (v := readLE m buf 1) mapped ex dest
  x86_block a
  have valid := (ex.2 280 (by decide +kernel)).1
  refine ⟨valid, _, .refl, rfl, rfl, ?_, ?_⟩
  · simp (config := { decide := true }) only [CopiedRegs, AcquiredAt, put_apply, ↓reduceIte]
    exact ⟨held, top, reg, size⟩
  · have copy := (Copy.start (m := m)).advance apart (by decide) (by decide)
    simpa only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using copy

/-- The first insertion uses its only slot for the inline copy. -/
theorem inlineByte (mapped : Mapped base coreAMD64StackCopy m)
    (ready : Ready r regs sp fresh ptr buf 1)
    (source : UserSpan p.readable buf 1) (dest : UserSpan p.writable ptr 1)
    (apart : DisjointRead ptr 1 buf 1)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 568, regs, .compare true (word 1) 1, m, fs⟩ (fun t =>
      t.pc = base + 280 ∧ t.fsBase = fs ∧ AtEnd r t.regs sp fresh ptr 1 ∧
      Copy.Prefix m t.mem buf ptr 1 1) :=
  inlineByteAt (beginPtr := 0) (count := 0) (array := fresh) mapped ready source dest
    apart ex

/-- The call leaves the source length and a return word in the private frame. -/
def pushed (m : Memory) (sp base : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 16#64) (word n)) sp (base + 272)

/-- The longer path enters the copy stub with RDI, RSI and RDX set
to the destination, source and byte count respectively. -/
theorem callCopyAt {beginPtr array : Word} {count : Nat}
    (mapped : Mapped base coreAMD64StackCopy m)
    (ready : ReadyAt r regs beginPtr count array sp fresh ptr buf n)
    (write : UserSpan p.writable sp 112)
    (target : (base + -7766048).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 259, regs, f, m, fs⟩ (fun t =>
      t.pc = base + -7766048 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 7 = ptr ∧ t.regs 6 = buf ∧ t.regs 2 = word n ∧
      AcquiredAt r t.regs beginPtr count array fresh ∧ t.mem = pushed m sp base n) := by
  obtain ⟨held, top, reg, src, size⟩ := ready
  x86_block mapped
  x86_frame top
  rw [size]
  have slot := Spend.xSlot (off := 16#64) (n := 8) write (by decide)
  refine ⟨slot, ?_⟩
  have a := Eval.mapStore (v := word n) mapped ex slot
  x86_block a
  x86_frame top
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BitVec.add_zero _
  · exact reg
  · exact src
  · exact size
  · simp (config := { decide := true }) only [AcquiredAt, put_apply, ↓reduceIte]
    exact held
  · simp only [pushed, BitVec.add_zero]
    rfl

/-- The first insertion spills its byte count and calls the copy stub. -/
theorem callCopy (mapped : Mapped base coreAMD64StackCopy m)
    (ready : Ready r regs sp fresh ptr buf n)
    (write : UserSpan p.writable sp 112)
    (target : (base + -7766048).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 259, regs, f, m, fs⟩ (fun t =>
      t.pc = base + -7766048 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 7 = ptr ∧ t.regs 6 = buf ∧ t.regs 2 = word n ∧
      Acquired r t.regs fresh ∧ t.mem = pushed m sp base n) :=
  callCopyAt (beginPtr := 0) (count := 0) (array := fresh) mapped ready write target ex

/-- After the copy call, the linked instructions pair the saved length
with the destination returned in RAX. -/
theorem resumeCopyAt {beginPtr array : Word} {count : Nat}
    (mapped : Mapped base coreAMD64StackCopy m)
    (held : AcquiredAt r regs beginPtr count array fresh)
    (top : regs 4 = sp + 8) (reg : regs 0 = ptr)
    (length : readLE m (sp + 16#64) 8 = word n)
    (read : UserSpan p.readable sp 112)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 272, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 280 ∧ t.fsBase = fs ∧
      CopiedRegs r t.regs beginPtr count array sp fresh ptr n ∧ t.mem = m) := by
  x86_block mapped 280
  x86_frame top
  have valid := (ex.2 280 (by decide +kernel)).1
  refine ⟨Spend.xSlot read (by decide), valid, _, .refl, rfl, rfl, ?_, rfl⟩
  simp (config := { decide := true }) only [CopiedRegs, AcquiredAt, put_apply, ↓reduceIte]
  exact ⟨held, top, reg, length⟩

/-- The first insertion reloads its length at the checked return link. -/
theorem resumeCopy (mapped : Mapped base coreAMD64StackCopy m)
    (held : Acquired r regs fresh) (top : regs 4 = sp + 8) (reg : regs 0 = ptr)
    (length : readLE m (sp + 16#64) 8 = word n)
    (read : UserSpan p.readable sp 112)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 272, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 280 ∧ t.fsBase = fs ∧ AtEnd r t.regs sp fresh ptr n ∧ t.mem = m) :=
  resumeCopyAt (beginPtr := 0) (count := 0) (array := fresh) mapped held top reg length
    read ex

end BtcLean.Impl.ISA.X86.StackCopy
