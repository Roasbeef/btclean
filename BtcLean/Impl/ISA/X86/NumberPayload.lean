import BtcLean.Impl.ISA.X86.NumberEntry
import BtcLean.Impl.ISA.X86.EvalLoop
import BtcLean.Impl.ISA.Core.Install
import BtcLean.Script.Num

/-!
  # The positive byte in the x86-64 Script number serializer

  The first iteration writes the number into a new one-byte buffer
  and fills in the local vector. A positive number no greater than 16
  fits in that byte without a sign suffix.

  Checked claims:
  * The loop terminates after one iteration.
  * The serializer copies all three pointers into its result vector.
  * The byte stored at the fresh pointer agrees with ScriptNum.encode.
-/

namespace BtcLean.Impl.ISA.X86.Number

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m : Memory}
  {base sp fs buf vec : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a
private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- The scratch vector holds the fresh pointer and identical finish
and capacity pointers. -/
def scratch (m : Memory) (sp buf : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 40#64) buf) (sp + 48#64) (buf + 1))
    (sp + 56#64) (buf + 1)

/-- At the sign test, the three header registers describe a one-byte
allocation. The stack and result pointers are unchanged. -/
def Ready (sp vec buf : Word) (regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 12 = vec ∧ regs 15 = buf ∧ regs 1 = buf + 1 ∧ regs 5 = buf + 1

/-- The linked loop writes exactly one payload byte, installs the scratch
vector and exits with a zero high word. -/
theorem payload {n : Nat} (hi : n ≤ 16) (num : r 6 = BitVec.ofNat 64 n)
    (mapped : Mapped base coreAMD64ScriptNum m)
    (access : UserSpan p.readable sp 128) (write : UserSpan p.writable sp 128)
    (stack : regs 4 = sp + 8) (live : Pending (r 7) (r 6) regs)
    (capacity : readLE m (sp + 8#64) 8 = 1)
    (ptr : regs 0 = buf) (dest : UserSpan p.writable buf 1)
    (apart : DisjointRead buf 1 sp 128)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    CheckedArrives p ⟨base + 262, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 319 ∧ t.fsBase = fs ∧ Ready sp (r 7) buf t.regs ∧
      t.mem = scratch (storeLE 1 m buf (r 6)) sp buf) := by
  obtain ⟨output, mag, byte, count, old⟩ := live
  x86_block mapped
  simp only [count, ptr, byte, zeroAdd, addZero]
  refine ⟨dest, ?_⟩
  have stored := Eval.mapStore (v := r 6) mapped ex dest
  x86_block stored
  simp (config := { decide := true }) only [count, ptr, zeroAdd, ↓reduceIte]
  x86_block stored
  rw [old, ite_eq_right (by decide)]
  x86_block stored
  simp only [stack, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd]
  have w40 := Spend.xSlot (off := 40#64) (n := 8) write (by decide)
  have w48 := Spend.xSlot (off := 48#64) (n := 8) write (by decide)
  have w56 := Spend.xSlot (off := 56#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), w40, ?_⟩
  erw [(apart.field 8 8 (by decide)).read_store, capacity]
  have first := Eval.mapStore (v := buf) stored ex w40
  x86_block first
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨w48, ?_⟩
  have second := Eval.mapStore (v := buf + 1) first ex w48
  x86_block second
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, mag]
  refine ⟨w56, ?_⟩
  have third := Eval.mapStore (v := 1 + buf) second ex w56
  x86_block third
  have done : r 6 >>> 8 = 0 := by
    rw [num]
    interval_cases n <;> decide
  rw [done, ite_eq_right (by decide), BitVec.add_comm 1 buf]
  have bound : 319 < coreAMD64ScriptNum.size := by decide +kernel
  refine ⟨(ex.2 319 bound).1, _, .refl, rfl, rfl, ?_, rfl⟩
  simp (config := { decide := true }) only [Ready, put_apply, ↓reduceIte, stack, output, and_true]

/-- The last byte has its sign bit clear and the saved input is nonnegative,
so neither sign adjustment changes the vector. -/
theorem sign {n : Nat} (hi : n ≤ 16) (num : r 6 = BitVec.ofNat 64 n)
    (mapped : Mapped base coreAMD64ScriptNum m)
    (ready : Ready sp vec buf regs)
    (access : UserSpan p.readable sp 128) (src : UserSpan p.readable buf 1)
    (stored : readLE m buf 1 = r 6) (value : readLE m (sp + 16#64) 8 = r 6)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    CheckedArrives p ⟨base + 319, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 340 ∧ t.fsBase = fs ∧ Ready sp vec buf t.regs ∧ t.mem = m) := by
  obtain ⟨stack, output, start, last, cap⟩ := ready
  x86_block mapped
  simp only [last, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [BitVec.add_zero, stored, num, ite_eq_right (by interval_cases n <;> decide)]
  refine ⟨src, ?_⟩
  x86_block mapped
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [value, num, ite_eq_right (by interval_cases n <;> decide)]
  have bound : 340 < coreAMD64ScriptNum.size := by decide +kernel
  refine ⟨(ex.2 340 bound).1, _, .refl, rfl, rfl, ?_, rfl⟩
  simp (config := { decide := true }) only [Ready, put_apply, ↓reduceIte, stack,
    output, start, last, cap, and_true]

/-- Three successive stores copy the vector into the caller's output
and the linked jump reaches the canary check. -/
theorem install (mapped : Mapped base coreAMD64ScriptNum m)
    (ready : Ready sp vec buf regs)
    (write : UserSpan p.writable vec 24)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    CheckedArrives p ⟨base + 340, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 58 ∧ t.fsBase = fs ∧ t.regs = regs ∧
      t.mem = Output.install m vec buf 1) := by
  obtain ⟨_, output, start, last, cap⟩ := ready
  x86_block mapped
  simp only [output, start, zeroAdd, addZero]
  have w0 : UserSpan p.writable vec 8 := by simpa using write.field 0 8 (by decide)
  have w8 := Spend.xSlot (off := 8#64) (n := 8) write (by decide)
  have w16 := Spend.xSlot (off := 16#64) (n := 8) write (by decide)
  refine ⟨w0, ?_⟩
  have first := Eval.mapStore (v := buf) mapped ex w0
  x86_block first
  simp only [output, last, zeroAdd]
  refine ⟨w8, ?_⟩
  have second := Eval.mapStore (v := buf + 1) first ex w8
  x86_block second
  simp only [output, cap, zeroAdd]
  refine ⟨w16, ?_⟩
  have third := Eval.mapStore (v := buf + 1) second ex w16
  x86_block third
  have bound : 58 < coreAMD64ScriptNum.size := by decide +kernel
  exact ⟨(ex.2 58 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The local vector changes only its three words in the frame. -/
theorem scratch_frame (m : Memory) (sp buf : Word) :
    Framed m (scratch m sp buf) (sp + 40#64) 24 := by
  unfold scratch
  rw [show sp + 56#64 = sp + 40#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
    show sp + 48#64 = sp + 40#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
  exact Output.install_frame m (sp + 40#64) buf 1

/-- The one-byte buffer and both updated vectors describe only the
requested number. The next instruction starts the canary check. -/
theorem encoded {n : Nat} (lo : 0 < n) (hi : n ≤ 16) (num : r 6 = BitVec.ofNat 64 n)
    (mapped : Mapped base coreAMD64ScriptNum m)
    (access : UserSpan p.readable sp 128) (write : UserSpan p.writable sp 128)
    (stack : regs 4 = sp + 8) (live : Pending (r 7) (r 6) regs)
    (capacity : readLE m (sp + 8#64) 8 = 1) (arg : readLE m (sp + 16#64) 8 = r 6)
    (ptr : regs 0 = buf) (dest : UserSpan p.writable buf 1) (src : UserSpan p.readable buf 1)
    (apart : DisjointRead buf 1 sp 128) (sep : DisjointRead (r 7) 24 buf 1)
    (output : UserSpan p.writable (r 7) 24)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    CheckedArrives p ⟨base + 262, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 58 ∧ t.fsBase = fs ∧ Ready sp (r 7) buf t.regs ∧
      Output.Holds t.mem (r 7) buf (buf + 1) (Script.ScriptNum.encode n) ∧
      t.mem = Output.install (scratch (storeLE 1 m buf (r 6)) sp buf) (r 7) buf 1) := by
  obtain ⟨pc, ⟨addr, rs, flags, heap, tls⟩, run, atSign, thread, ready, state⟩ :=
    payload (f := f) (fs := fs) hi num mapped access write stack live capacity ptr dest apart ex
  dsimp only at atSign thread ready state
  subst addr tls
  have stored : readLE heap buf 1 = r 6 := by
    rw [state, scratch_frame _ _ _ _ _ (apart.flip.storeField 40 24 (by decide)), readByte, num]
    simp only [storeLE, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte]
    interval_cases n <;> decide
  have value : readLE heap (sp + 16#64) 8 = r 6 := by
    rw [state]
    simp (disch := decide) only [scratch, DisjointRead.read_field]
    exact ((apart.field 16 8 (by decide)).read_store _ _).trans arg
  have image : Mapped base coreAMD64ScriptNum heap := Eval.preserve run mapped ex
  obtain ⟨_, ⟨addr, rs', flags', heap', tls⟩, check, atInstall, thread, next, same⟩ :=
    sign (f := flags) (fs := fs) hi num image ready access src stored value ex
  dsimp only at atInstall thread next same
  subst addr tls heap'
  obtain ⟨_, t, put, atExit, thread, held, installed⟩ :=
    install (f := flags') (fs := fs) image next output ex
  refine ⟨pc, t, (run.trans check).trans put, atExit, thread, held.symm ▸ next, ?_, ?_⟩
  · have enc : Script.ScriptNum.encode n = [UInt8.ofNat n] := by
      interval_cases n <;> decide +kernel
    rw [installed, enc]
    apply Output.install_holds (data := [UInt8.ofNat n]) sep
    intro i h
    have : i = 0 := by simpa using h
    subst i
    rw [readByte, num] at stored
    change heap (buf + 0#64) = (UInt8.ofNat n).toBitVec
    rw [BitVec.add_zero]
    change heap buf = BitVec.ofNat 8 n
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) stored
  · rw [installed, state]

end BtcLean.Impl.ISA.X86.Number
