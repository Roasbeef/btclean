import BtcLean.Impl.ISA.X86.ExecuteZero

/-!
  # The first Step completion checks on x86-64

  Step counts the main and alternate stacks after the opcode returns.
  At the end of the current script it checks conditional depth and
  calls DropN on the alternate stack, even at depth zero.

  Checked claims:
  * Main depth at most 1000 and alternate depth zero pass the stack limit.
  * At equal cursor and length, a nil tokenizer error and zero
    conditional depth lead to DropN with the index advanced.
  * The one-byte script takes this path with the index set to one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs vm : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- A nil error and an aggregate depth at most 1000 reach the opcode index update. -/
theorem stackLimitWithin {d : Nat} (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (frame : UserSpan p.readable sp 440)
    (read : UserSpan p.readable vm 440)
    (top : r 4 = sp + 128) (nil : r 0 = 0) (saved : readLE m (sp + 384#64) 8 = vm)
    (main : readLE m (vm + 296) 8 = BitVec.ofNat 64 d) (limit : d ≤ 1000)
    (empty : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 331, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 376 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.mem = m) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, saved, main, empty]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have signed : ((BitVec.ofNat 64 d).truncate 32).toInt = d := by
    rw [BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have low (x : BitVec 32) : ((x.zeroExtend 64).truncate 32) = x := by
    simp [BitVec.zeroExtend, BitVec.truncate]
  have add (x : Word) : x + 0 = x := BitVec.add_zero x
  simp only [add, low, signed]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, show ((1000 : Word).truncate 32).toInt = 1000 by decide]
    omega)]
  refine ⟨?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- A nil error and an aggregate depth of one reach the opcode index update. -/
theorem stackLimit (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (frame : UserSpan p.readable sp 440)
    (read : UserSpan p.readable vm 440)
    (top : r 4 = sp + 128) (nil : r 0 = 0) (saved : readLE m (sp + 384#64) 8 = vm)
    (one : readLE m (vm + 296) 8 = 1) (empty : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 331, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 376 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.mem = m) := by
  exact stackLimitWithin (d := 1) mapped ex frame read top nil saved one (by decide) empty

/-- On script completion the index updates before Step saves
the return link for DropN. -/
def beforeDropAt (m : Memory) (sp vm next : Word) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 160) next) (sp + 120) (btcdAMD64EngineStepBase + 453)

/-- The advanced opcode index and new link are the only writes
between the stack check and DropN. -/
def beforeDrop (m : Memory) (sp vm : Word) : Memory :=
  beforeDropAt m sp vm 1

/-- The linked DropN call receives the alternate stack and count
zero after the opcode index advances to the supplied value. -/
def DropAt (m : Memory) (sp fs vm g next : Word) (t : State) : Prop :=
  t.pc = btcdAMD64DropNBase ∧ t.regs 4 = sp + 120 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = vm + 320 ∧ t.regs 3 = 0 ∧ t.mem = beforeDropAt m sp vm next

/-- Step writes one to the opcode index and then pushes the return
address for DropN. The arguments are the alternate stack and count zero. -/
def DropCall (m : Memory) (sp fs vm g : Word) (t : State) : Prop :=
  DropAt m sp fs vm g 1 t

/-- With the cursor equal to the script length and no tokenizer
error, an empty conditional stack takes Step to DropN. The updated
opcode index is independent of the script's byte length. -/
theorem terminalDone {ordinal length : Word}
    (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (frame : UserSpan p.writable sp 440) (top : r 4 = sp + 128) (base : r 5 = sp + 368)
    (lo : r 46 = 0) (hi : r 47 = 0) (ptr : r 0 = vm) (idx : readLE m (vm + 160) 8 = ordinal)
    (nil : readLE m (vm + 248) 8 = 0) (cursor : readLE m (vm + 204) 4 = length)
    (size : readLE m (vm + 184) 8 = length) (depth : readLE m (vm + 360) 8 = 0)
    (alt : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 376, r, f, m, fs⟩
      (DropAt m sp fs vm (r 14) (ordinal + 1)) := by
  x86_block mapped
  simp only [zeroAdd, ptr, idx]
  refine ⟨⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide)⟩, ?_⟩
  have image := mapped.afterStore 8 (ordinal + 1) (safe.storeField 160 8 (by decide))
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, nil]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, cursor, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, depth]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, alt]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot frame (by decide), ?_, _, .refl, rfl, rfl, base, rfl, rfl,
    lo, hi, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- At the end of the one-byte script Step increments the opcode
index and checks for a tokenizer error and unbalanced conditionals
before calling DropN on the alternate stack. -/
theorem singleDone (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (frame : UserSpan p.writable sp 440) (top : r 4 = sp + 128) (base : r 5 = sp + 368)
    (lo : r 46 = 0) (hi : r 47 = 0) (ptr : r 0 = vm) (idx : readLE m (vm + 160) 8 = 0)
    (nil : readLE m (vm + 248) 8 = 0) (cursor : readLE m (vm + 204) 4 = 1)
    (size : readLE m (vm + 184) 8 = 1) (depth : readLE m (vm + 360) 8 = 0)
    (alt : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 376, r, f, m, fs⟩
      (DropCall m sp fs vm (r 14)) := by
  exact terminalDone (ordinal := 0) (length := 1) (fs := fs) (f := f) mapped ex safe
    read write frame top base lo hi ptr idx nil cursor size depth alt

end BtcLean.Impl.ISA.X86.Execute
