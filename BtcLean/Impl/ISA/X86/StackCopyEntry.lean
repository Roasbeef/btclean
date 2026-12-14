import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Growth requests for a full x86-64 stack

  The caller passes the previous end as the insertion position.
  The helper computes the number of elements from the end and begin
  pointers before selecting a capacity.

  Checked claims:
  * The prologue saves the six registers and TLS canary.
  * A null stack requests room for one 24-byte header.
  * Depths 1 through 1000 request twice the old number of headers.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m : Memory}
  {base sp fs canary : Word}

/-- The private frame holds all six callee saves and the canary. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 104#64) 8 = r 15 ∧ readLE m (sp + 96#64) 8 = r 14 ∧
  readLE m (sp + 88#64) 8 = r 13 ∧ readLE m (sp + 80#64) 8 = r 12 ∧
  readLE m (sp + 72#64) 8 = r 5 ∧ readLE m (sp + 64#64) 8 = r 3 ∧
  readLE m (sp + 48#64) 8 = canary

/-- The stack and cursor are null. The caller passes the source
pointer in RDX and the insertion position in RSI. -/
def Initial (sp : Word) (r regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 5 = 0 ∧ regs 12 = 0 ∧ regs 7 = r 7 ∧
  regs 0 = 0 ∧ regs 6 = 0

/-- A stack with room for no extra elements retains both its end
iterator and the element count computed from the byte distance. -/
def FullAt (sp beginPtr : Word) (n : Nat) (r regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 5 = beginPtr + word (24 * n) ∧ regs 12 = beginPtr ∧
  regs 7 = r 7 ∧ regs 0 = word n ∧ regs 6 = beginPtr + word (24 * n)

set_option maxHeartbeats 1400000 in
-- Include the six saves and both spills before computing the new capacity.
/-- The checked prologue divides the difference of the stack iterators
by 24. Through depth 1000 it keeps the old begin and end, exact
count, frame, guard and source for the growth calculation. -/
theorem startFull {beginPtr : Word} {n : Nat} (limit : n ≤ 1000)
    (mapped : Mapped base coreAMD64StackCopy m)
    (safe : DisjointRead sp 112 base coreAMD64StackCopy.size)
    (write : UserSpan p.writable sp 112) (stack : r 4 = sp + 112)
    (vec : UserSpan p.readable (r 7) 24) (outside : DisjointRead sp 112 (r 7) 24)
    (header : Output.Header m (r 7) beginPtr
      (beginPtr + word (24 * n)) (beginPtr + word (24 * n)))
    (pos : r 6 = beginPtr + word (24 * n))
    (tls : UserSpan p.readable (fs + 40) 8) (apart : DisjointRead sp 112 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 89 ∧ t.fsBase = fs ∧ FullAt sp beginPtr n r t.regs ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r ∧
      readLE t.mem (sp + 16#64) 8 = r 2) := by
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 6 x86_save mapped safe stack write
  rename_i after pushes
  x86_frame stack
  have front : UserSpan p.readable (r 7) 8 := by simpa using vec.field 0 8 (by decide)
  simp only [addZero]
  refine ⟨Spend.xSlot vec (by decide), front, ?_⟩
  obtain ⟨first, finish, _⟩ := VectorFrame.header pushes outside header
  rw [finish, first]
  x86_save mapped safe stack write
  rename_i now stored
  refine ⟨tls, ?_⟩
  erw [stored _ _ apart, value]
  x86_save mapped safe stack write
  rename_i current filled
  have bound : 89 < coreAMD64StackCopy.size := by decide +kernel
  have count : (beginPtr + word (24 * n) - beginPtr).sshiftRight 3 *
      12297829382473034411#64 = word n := RV64.Eval.count beginPtr (n := n) (by omega)
  have small : word n ≠ 384307168202282325 := by
    intro h
    have bad := congrArg BitVec.toNat h
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at bad
    change n = 384307168202282325 at bad
    omega
  rw [count, ite_eq_right (by simpa using small)]
  refine ⟨(ex.2 89 bound).1, _, .refl, rfl, rfl, ?_, filled, ?_⟩
  · simp (config := { decide := true }) only [FullAt, put_apply, ↓reduceIte, pos, and_true]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

/-- Copy insertion on a null stack starts with two null iterators.
The caller registers, TLS word and source pointer are saved. -/
theorem start (mapped : Mapped base coreAMD64StackCopy m)
    (safe : DisjointRead sp 112 base coreAMD64StackCopy.size)
    (write : UserSpan p.writable sp 112) (stack : r 4 = sp + 112)
    (vec : UserSpan p.readable (r 7) 24) (outside : DisjointRead sp 112 (r 7) 24)
    (empty : Output.Header m (r 7) 0 0 0) (pos : r 6 = 0)
    (tls : UserSpan p.readable (fs + 40) 8) (apart : DisjointRead sp 112 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 89 ∧ t.fsBase = fs ∧ Initial sp r t.regs ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r ∧
      readLE t.mem (sp + 16#64) 8 = r 2) := by
  simpa [FullAt, Initial, word] using startFull (f := f) (beginPtr := 0) (n := 0)
    (by decide) mapped safe write stack vec outside (by simpa [word] using empty)
    (by simpa [word] using pos) tls apart value ex

/-- The two empty ranges, insertion position and destination survive
in callee-saved registers during allocation. -/
def Pending (r regs : Nat → Word) : Prop :=
  regs 5 = 0 ∧ regs 12 = 0 ∧ regs 13 = r 7 ∧ regs 14 = 0 ∧ regs 3 = 0

/-- The linked copy helper calls the mapped operator new. -/
theorem new_address (bias : Word) :
    bias + coreAMD64StackCopyBase + 0x33d460 = bias + coreAMD64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The first element requires a single 24-byte allocation. The helper
saves the capacity in elements and pushes the precise return word. -/
theorem request (mapped : Mapped base coreAMD64StackCopy m)
    (safe : DisjointRead sp 112 base coreAMD64StackCopy.size)
    (read : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112) (init : Initial sp r regs)
    (saved : Saved m sp canary r) (src : readLE m (sp + 16#64) 8 = r 2)
    (target : (base + 0x33d460).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 89, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x33d460 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = 24 ∧
      readLE t.mem sp 8 = base + 540 ∧ Pending r t.regs ∧
      readLE t.mem (sp + 16#64) 8 = r 2 ∧ readLE t.mem (sp + 24#64) 8 = 1 ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r) := by
  obtain ⟨stack, bp, first, arg, size, cursor⟩ := init
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  x86_block mapped
  simp (config := { decide := true }) only [bp, first, arg, size, cursor, ↓reduceIte, put_apply,
    true_and]
  x86_save mapped safe stack write
  rename_i image frame
  rw [first]
  x86_block image
  x86_block image
  x86_frame stack
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [Scan.read_eight, ite_eq_left (by decide)]
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, true_and, BitVec.add_assoc,
    BitVec.reduceAdd]
  x86_save mapped safe stack write
  rename_i current kept
  x86_block current
  x86_frame stack
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, ?_, rfl,
    ?_, ?_, ?_, ?_, Framed.write (by decide) kept, ?_⟩
  · exact BitVec.add_zero sp
  · dsimp only
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  · simp (config := { decide := true }) only [Pending, put_apply, ↓reduceIte, bp, first,
      and_true]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, src]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field]
    exact saved

/-- The allocator sees the old begin and end, stack address,
insertion offset and insertion iterator in the saved registers. -/
def PendingAt (beginPtr : Word) (n : Nat) (r regs : Nat → Word) : Prop :=
  regs 5 = beginPtr + word (24 * n) ∧ regs 12 = beginPtr ∧ regs 13 = r 7 ∧
  regs 14 = word (24 * n) ∧ regs 3 = beginPtr + word (24 * n)

/-- A full stack of positive depth at most 1000 requests room for
twice as many elements. The pushed link and callee saves retain
both old iterators and the exact insertion offset. -/
theorem requestFull {n : Nat} {beginPtr : Word} (pos : 0 < n) (bound : n ≤ 1000)
    (mapped : Mapped base coreAMD64StackCopy m)
    (safe : DisjointRead sp 112 base coreAMD64StackCopy.size)
    (read : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112) (init : FullAt sp beginPtr n r regs)
    (saved : Saved m sp canary r) (src : readLE m (sp + 16#64) 8 = r 2)
    (target : (base + 0x33d460).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 89, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x33d460 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = word (48 * n) ∧
      readLE t.mem sp 8 = base + 540 ∧ PendingAt beginPtr n r t.regs ∧
      readLE t.mem (sp + 16#64) 8 = r 2 ∧ readLE t.mem (sp + 24#64) 8 = word (2 * n) ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r) := by
  obtain ⟨stack, bp, first, arg, size, cursor⟩ := init
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  x86_block mapped
  have value (k : Nat) (small : k ≤ 48000) : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have positive (k : Nat) (h : 0 < k) (small : k ≤ 48000) : word k ≠ 0 := by
    intro he
    have bad := congrArg BitVec.toNat he
    rw [value _ small] at bad
    simp at bad
    omega
  have different : beginPtr ≠ beginPtr + word (24 * n) := by
    intro h
    have eq := congrArg (fun v => v - beginPtr) h.symm
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at eq
    exact positive _ (by omega) (by omega) eq
  have twice : word n + word n = word (2 * n) := by rw [two_mul, word, word, BitVec.ofNat_add]
  have noCarry : ¬(word (2 * n)).toNat < (word n).toNat := by
    rw [value _ (by omega), value _ (by omega)]
    omega
  simp (config := { decide := true }) only [bp, first, arg, size, cursor,
    beq_eq_false_iff_ne.mpr different, Bool.not_false, ↓reduceIte, put_apply,
    true_and, twice, decide_eq_false noCarry]
  x86_save mapped safe stack write
  rename_i image frame
  rw [first]
  have clear (x : Word) :
      BitVec.zeroExtend 64 (BitVec.truncate (8 * 1) (x &&& ~~~255 ||| 0)) = 0 := by
    suffices h : BitVec.truncate 8 (x &&& ~~~255 ||| 0) = 0 by
      rw [show 8 * 1 = 8 from rfl, h]; rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  rw [clear, ite_eq_right (by decide)]
  x86_block image
  have nonzero := positive (2 * n) (by omega) (by omega)
  rw [ite_eq_left (by simpa using nonzero)]
  x86_block image
  x86_frame stack
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  have safeCap : (word (2 * n)).toNat < (384307168202282325 : Word).toNat := by
    rw [value _ (by omega)]
    change 2 * n < 384307168202282325
    omega
  rw [Scan.read_eight, decide_eq_true safeCap, ite_eq_left (by simp)]
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, true_and, BitVec.add_assoc,
    BitVec.reduceAdd]
  x86_save mapped safe stack write
  rename_i current kept
  x86_block current
  x86_frame stack
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, Framed.write (by decide) kept, ?_⟩
  · exact BitVec.add_zero sp
  · change (word (2 * n) + (word (2 * n) <<< 1 + 0)) <<< 3 = word (48 * n)
    apply BitVec.eq_of_toNat_eq
    simp only [addZero, BitVec.toNat_shiftLeft, BitVec.toNat_add, value (2 * n) (by omega),
      value (48 * n) (by omega), Nat.shiftLeft_eq]
    omega
  · dsimp only
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  · simp (config := { decide := true }) only [PendingAt, put_apply, ↓reduceIte, bp, first,
      and_true, true_and]
    rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm beginPtr,
      BitVec.add_sub_cancel]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, src]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field]
    exact saved

end BtcLean.Impl.ISA.X86.StackCopy
