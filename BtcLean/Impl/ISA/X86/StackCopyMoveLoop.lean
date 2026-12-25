import BtcLean.Impl.ISA.Core.Relocated
import BtcLean.Impl.ISA.X86.StackCopyGrowCopy

/-!
  # Moving earlier elements into a growing x86-64 stack

  When appending to a full vector, the helper constructs the new
  item first, then copies the old headers to the start of the
  new allocation. Each iteration reads and writes 24 bytes.

  Checked claims:
  * The new element's end pointer advances before relocation.
  * The checked loop copies every previous header and preserves all
    reads outside the copied prefix.
-/
namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Eval.Payload (GrowthRequest withBuffer bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn beginPtr array limit : Word} {n count : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

variable {endPtr src dest : Word}

/-- The copy loop carries the bounds of the old array, the original
stack object, the new allocation and the current source and destination. -/
def Moving (sp beginPtr endPtr array src dest : Word) (r regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 5 = endPtr ∧ regs 12 = beginPtr ∧ regs 13 = r 7 ∧
    regs 3 = endPtr ∧ regs 15 = array ∧ regs 0 = src ∧ regs 2 = dest

/-- The loop writes the first two pointers together and the last one
separately. The loads all precede the first write. -/
def moved (m : Memory) (src dest : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m dest (readLE m src 8))
    (dest + 8) (readLE m (src + 8) 8)) (dest + 16) (readLE m (src + 16) 8)

/-- The linked helper sets the end of the new element and starts the
copy loop when the previous array contains at least one element. -/
theorem beginMove (mapped : Mapped base coreAMD64StackCopy m)
    (held : CopiedRegs r regs beginPtr count array sp fresh ptr n)
    (space : UserSpan p.writable fresh 24)
    (more : 0 < count) (bound : count ≤ 1000)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 280, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 304 ∧ t.fsBase = fs ∧
      Moving sp beginPtr (beginPtr + word (24 * count)) array beginPtr array r t.regs ∧
      t.mem = filledHeader m fresh ptr n) := by
  obtain ⟨⟨bp, old, dst, addr, left, headPtr⟩, stack, data, size⟩ := held
  x86_block mapped
  simp only [addr, data, size, zeroAdd]
  have middle := Spend.xSlot (off := 8#64) (n := 8) space (by decide)
  refine ⟨middle, ?_⟩
  have e := Eval.mapStore (v := ptr + word n) mapped ex middle
  x86_block e
  have diff : beginPtr + word (24 * count) ≠ beginPtr := by
    simpa [word] using Ne.symm (mt (Relocated.sameSlot beginPtr (Nat.zero_le _)
      (bound.trans (by decide))).mp more.ne)
  rw [left, old, ite_eq_right (by simp [diff])]
  x86_block e 304
  exact ⟨(ex.2 304 (by decide +kernel)).1, _, .refl, rfl, rfl,
    ⟨stack, bp, old, dst, left, headPtr, old, headPtr⟩, rfl⟩

/-- One checked iteration copies the old header and advances both
cursors, returning to the loop exactly when another header remains. -/
theorem moveOne (mapped : Mapped base coreAMD64StackCopy m)
    (space : UserSpan p.writable dest 24) (read : UserSpan p.readable src 24)
    (held : Moving sp beginPtr endPtr array src dest r regs)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 304, regs, f, m, fs⟩ (fun t =>
      t.pc = (if src + 24 ≠ endPtr then base + 304 else base + 333) ∧ t.fsBase = fs ∧
      Moving sp beginPtr endPtr array (src + 24) (dest + 24) r t.regs ∧
      t.mem = moved m src dest) := by
  obtain ⟨stack, bp, old, dst, left, headPtr, fromPtr, toPtr⟩ := held
  x86_block mapped
  simp only [fromPtr, toPtr, zeroAdd, addZero, BitVec.add_zero, BitVec.reduceNeg, BitVec.reduceAdd]
  have front : UserSpan p.readable src 16 := by simpa using read.field 0 16 (by decide)
  have lo : UserSpan p.writable dest 8 := by simpa using space.field 0 8 (by decide)
  have pair : UserSpan p.writable dest 16 := by simpa using space.field 0 16 (by decide)
  refine ⟨front, Spend.xSlot read (by decide), pair, ?_⟩
  have a := Eval.mapStore (v := readLE m src 8) mapped ex lo
  have b := Eval.mapStore (v := readLE m (src + 8) 8) a ex
    (Spend.xSlot (off := 8#64) (n := 8) space (by decide))
  x86_block b
  simp only [zeroAdd, BitVec.reduceNeg, BitVec.reduceAdd]
  have tail := Spend.xSlot (off := 16#64) (n := 8) space (by decide)
  refine ⟨tail, ?_⟩
  have c := Eval.mapStore (v := readLE m (src + 16) 8) b ex tail
  x86_block c
  simp only [left, Bool.not_eq_true', beq_eq_false_iff_ne,
    show (endPtr ≠ src + 24) = (src + 24 ≠ endPtr) by exact propext ne_comm]
  have valid : (if src + 24 ≠ endPtr then base + 304 else base + 333).toNat < 2 ^ 47 := by
    split
    · exact (ex.2 304 (by decide +kernel)).1
    · exact (ex.2 333 (by decide +kernel)).1
  exact ⟨valid, _, .refl, rfl, rfl,
    ⟨stack, bp, old, dst, left, headPtr, rfl, rfl⟩, rfl⟩

private theorem moved_frame (m : Memory) (src dest : Word) :
    Framed m (moved m src dest) dest 24 := by
  unfold moved
  iterate 2 apply Framed.write (by decide)
  intro a j safe
  exact (Output.narrow safe (by decide : 8 ≤ 24)).read_store _ _

private theorem moved_header {a b c : Word} (head : Output.Header m src a b c) :
    Output.Header (moved m src dest) dest a b c := by
  unfold Output.Header moved
  refine ⟨?_, ?_, (Scan.read_eight ..).trans head.2.2⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero dest]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [BitVec.add_zero]
    exact (Scan.read_eight ..).trans head.1
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight ..).trans head.2.1

/-- The checked loop moves the remaining old headers into the new
array. It exits as soon as the source cursor reaches the old end. -/
theorem relocate {heap : Memory} {regs : Nat → Word} {f : Flags} {i : Nat}
    (mapped : Mapped base coreAMD64StackCopy heap)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size)
    (read : UserSpan p.readable beginPtr (24 * count))
    (write : UserSpan p.writable array (24 * count))
    (apart : DisjointRead array (24 * count) beginPtr (24 * count))
    (bound : count ≤ 1024) (more : i < count)
    (prev : Relocated m heap beginPtr array i)
    (held : Moving sp beginPtr (beginPtr + word (24 * count)) array
      (beginPtr + word (24 * i)) (array + word (24 * i)) r regs) :
    CheckedArrives p ⟨base + 304, regs, f, heap, fs⟩ (fun t =>
      t.pc = base + 333 ∧ t.fsBase = fs ∧
      Moving sp beginPtr (beginPtr + word (24 * count)) array (beginPtr + word (24 * count))
        (array + word (24 * count)) r t.regs ∧ Relocated m t.mem beginPtr array count) := by
  obtain ⟨valid, ⟨pc, next, flags, mem, thread⟩, steps, branch, tls, saved, value⟩ :=
    moveOne (f := f) (fs := fs) mapped (write.field (24 * i) 24 (by omega))
      (read.field (24 * i) 24 (by omega)) held ex
  dsimp only at branch tls saved value
  subst thread
  rw [Relocated.advanceSlot, Relocated.advanceSlot] at saved
  rw [Relocated.advanceSlot] at branch
  have movedAll : Relocated m mem beginPtr array (i + 1) := by
    rw [value]
    exact prev.advance apart more bound (moved_frame _ _ _) (fun _ _ _ => moved_header)
  by_cases last : i + 1 = count
  · rw [last, ite_eq_right (by simp)] at branch
    rw [last] at saved movedAll
    exact ⟨valid, _, steps, branch, rfl, saved, movedAll⟩
  rw [ite_eq_left (mt (Relocated.sameSlot beginPtr (by omega) bound).mp last)] at branch
  subst pc
  obtain ⟨_, w, rest, result⟩ := relocate (heap := mem) (regs := next) (f := flags)
    (i := i + 1) (Eval.preserve steps mapped ex) ex read write apart bound
    (by omega : i + 1 < count) movedAll saved
  exact ⟨valid, w, steps.trans rest, result⟩
termination_by count - i

end BtcLean.Impl.ISA.X86.StackCopy
