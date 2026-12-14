import BtcLean.Impl.ISA.X86.StackCopyRequest
import BtcLean.Impl.ISA.X86.MemmoveRuntime

/-!
  # The x86-64 copy constructor chooses how to copy the bytes

  After allocating the payload, the helper initializes both cursors
  to its start and stores the one-past pointer at the end of the
  element header. The live source supplies the two copy arguments.

  Checked claims:
  * The new element has size zero and capacity equal to the payload length.
  * The inline copy runs for a single byte. Larger inputs use memmove.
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


/-- The initial element has its start, current end and capacity installed. -/
def prepared (m : Memory) (fresh ptr : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m fresh ptr) (fresh + 8) ptr)
    (fresh + 16#64) (ptr + word n)

/-- The copy branch keeps both the slot being filled and the start
of the header allocation alongside its copy arguments. -/
def ReadyAt (r regs : Nat → Word) (beginPtr : Word) (count : Nat)
    (array sp fresh ptr buf : Word) (n : Nat) : Prop :=
  AcquiredAt r regs beginPtr count array fresh ∧ regs 4 = sp + 8 ∧
    regs 1 = ptr ∧ regs 6 = buf ∧ regs 2 = word n

/-- At the length branch the constructor keeps the allocation pointers,
source pointer and byte count in the same registers on both paths. -/
def Ready (r regs : Nat → Word) (sp fresh ptr buf : Word) (n : Nat) : Prop :=
  Acquired r regs fresh ∧ regs 4 = sp + 8 ∧ regs 1 = ptr ∧ regs 6 = buf ∧ regs 2 = word n

/-- The initialization writes only the element's three pointers. -/
theorem prepared_frame (m : Memory) (fresh ptr : Word) (n : Nat) :
    Framed m (prepared m fresh ptr n) fresh 24 := by
  unfold prepared
  iterate 2 apply Framed.write (by decide)
  intro a j safe
  exact (Output.narrow safe (by decide : 8 ≤ 24)).read_store _ _

/-- With a legal nonempty source, the linked length comparison
selects the inline byte branch exactly when the length is one. -/
theorem prepareDataAt {beginPtr array limit : Word} {count : Nat}
    (mapped : Mapped base coreAMD64StackCopy m)
    (stack : regs 4 = sp + 8) (acquired : AcquiredAt r regs beginPtr count array fresh)
    (slot : readLE m (sp + 16#64) 8 = r 2)
    (length : readLE m (sp + 32#64) 8 = word n)
    (alloc : regs 0 = ptr) (access : UserSpan p.readable sp 112)
    (source : UserSpan p.readable (r 2) 24) (dest : UserSpan p.writable fresh 24)
    (item : Output.Header m (r 2) buf (buf + word n) limit)
    (pos : 0 < n) (bound : n ≤ 520)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 206, regs, f, m, fs⟩ (fun t =>
      t.pc = (if n = 1 then base + 568 else base + 259) ∧ t.fsBase = fs ∧
      ReadyAt r t.regs beginPtr count array sp fresh ptr buf n ∧
      t.flags = .compare true (word n) 1 ∧
      t.mem = prepared m fresh ptr n) := by
  obtain ⟨bp, old, dst, addr, left, head⟩ := acquired
  x86_block mapped
  x86_frame stack
  rw [slot, length, addr, alloc]
  simp only [addZero, item.1, item.2.1]
  have front : UserSpan p.readable (r 2) 8 := by simpa using source.field 0 8 (by decide)
  have lo : UserSpan p.writable fresh 8 := by simpa using dest.field 0 8 (by decide)
  have pair : UserSpan p.writable fresh 16 := by simpa using dest.field 0 16 (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), front,
    Spend.xSlot source (by decide), pair, ?_⟩
  have a := Eval.mapStore (v := ptr) mapped ex lo
  have b := Eval.mapStore (v := ptr) a ex (Spend.xSlot (off := 8#64) (n := 8) dest (by decide))
  x86_block b
  simp only [addr, zeroAdd, BitVec.add_comm (word n) ptr]
  have tail := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨tail, ?_⟩
  have c := Eval.mapStore (v := ptr + word n) b ex tail
  x86_block c
  have diff : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have one : (1 : Word).toInt = 1 := rfl
  rw [diff, Tokenizer.word_signed (by omega), one]
  simp only [show (decide ((n : Int) ≤ 1) = true) = (n = 1) from propext (by simp; omega)]
  have valid : (if n = 1 then base + 568 else base + 259).toNat < 2 ^ 47 := by
    split
    · exact (ex.2 568 (by decide +kernel)).1
    · exact (ex.2 259 (by decide +kernel)).1
  refine ⟨valid, _, .refl, rfl, rfl, ?_, rfl, rfl⟩
  simp (config := { decide := true }) only [ReadyAt, AcquiredAt, put_apply, ↓reduceIte,
    stack, bp, left, old, dst, addr, head, and_true]

/-- The first insertion has no old range and uses the base slot. -/
theorem prepareData (mapped : Mapped base coreAMD64StackCopy m)
    (stack : regs 4 = sp + 8) (acquired : Acquired r regs fresh)
    (slot : readLE m (sp + 16#64) 8 = r 2)
    (length : readLE m (sp + 32#64) 8 = word n)
    (alloc : regs 0 = ptr) (access : UserSpan p.readable sp 112)
    (source : UserSpan p.readable (r 2) 24) (dest : UserSpan p.writable fresh 24)
    (item : Output.Header m (r 2) buf (buf + word n) (buf + word n))
    (pos : 0 < n) (bound : n ≤ 520)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 206, regs, f, m, fs⟩ (fun t =>
      t.pc = (if n = 1 then base + 568 else base + 259) ∧ t.fsBase = fs ∧
      Ready r t.regs sp fresh ptr buf n ∧ t.flags = .compare true (word n) 1 ∧
      t.mem = prepared m fresh ptr n) :=
  prepareDataAt (beginPtr := 0) (count := 0) (array := fresh) mapped stack acquired slot length
    alloc access source dest item pos bound ex

end BtcLean.Impl.ISA.X86.StackCopy
