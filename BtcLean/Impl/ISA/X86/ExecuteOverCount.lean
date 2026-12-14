import BtcLean.Impl.ISA.X86.ExecuteNop
import BtcLean.Impl.ISA.X86.EngineResult

/-!
  # Operation count failure at x86-64 executeOpcode

  After 201 counted operations the next OP_NOP takes the error
  branch. The conversion helper receives the error on the stack.

  Checked claims:
  * The engine stores count 202 before calling convT with error 15.
  * After conversion the opcode, Step and loop return the error
    interface through their original links without changing memory.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vm bp ra : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a
private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

open BtcLean.Impl.ISA.Tokenizer (word)

/-- The conversion reads an ErrTooManyOperations record from
the opcode frame after the increment to 202. -/
def OverRequest (m : Memory) (sp fs vm g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp + 40 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
  s.regs 3 = sp + 88 ∧ Framed (storeLE 8 m (vm + 376) 202) s.mem sp 112 ∧
  readLE s.mem (sp + 40) 8 = btcdAMD64ExecuteOpcodeBase + 312 ∧
  Spend.ErrorAt s.mem (sp + 88) 15 0xacd11f 35

/-- The linked count check stores 202 and calls convT with the
error record before the last OP_NOP can reach dispatch. -/
theorem requestCountError (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable (r 3) 1) (byte : readLE m (r 3) 1 = 97)
    (engine : UserSpan p.readable vm 440) (writable : UserSpan p.writable vm 440)
    (safe : DisjointRead vm 440 btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (count : readLE m (vm + 376) 8 = word 201)
    (tap : readLE m (vm + 424) 8 = 0) (ptr : r 0 = vm) (pos : r 4 = sp + 48)
    (write : UserSpan p.writable sp 440)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (apart : DisjointRead sp 440 btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩
      (OverRequest m sp fs vm (r 14)) := by
  x86_block mapped
  simp only [zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, ptr, tap]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, ptr, count]
  refine ⟨Spend.xSlot engine (by decide), Spend.xSlot writable (by decide), ?_⟩
  have image := mapped.afterStore 8 (word 201 + 1) (safe.storeField 376 8 (by decide))
  x86_block image
  x86_block image
  simp only [zeroAdd, pos, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  let charged := storeLE 8 m (vm + 376) (word 201 + 1)
  have initial : Framed charged charged sp 440 := fun _ _ _ => rfl
  x86_execute_store image apart write
  simp only [zeroAdd, pos, BitVec.add_assoc, BitVec.reduceAdd]
  x86_execute_store image apart write
  simp only [zeroAdd, pos, BitVec.add_assoc, BitVec.reduceAdd]
  x86_execute_store image apart write
  simp only [zeroAdd, pos, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, lo, hi, rfl,
    rfl, ?_, ?_⟩
  · dsimp only
    decide
  · iterate 4
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- The conversion result becomes the data pointer of the returned
error interface. The method restores BP and returns to the saved PC. -/
theorem leaveCount (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (stack : r 4 = sp + 48) (saved : readLE m (sp + 112) 8 = bp)
    (address : readLE m (sp + 120) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (read : UserSpan p.readable sp 440) :
    RunToRet (some p) ⟨btcdAMD64ExecuteOpcodeBase + 312, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [stack, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 120) 8).toNat < 2 ^ 47 := by rwa [address]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, address, rfl, saved⟩


/-- Step forwards the nonnil error interface to its caller. -/
theorem leaveFailedStep (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable sp 440) (failed : r 0 = btcdAMD64ErrorITabBase)
    (top : r 4 = sp + 128)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31) :
    RunToRet (some p) ⟨btcdAMD64EngineStepBase + 331, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 3 = r 0 ∧ t.regs 1 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [ite_eq_left (by rw [failed]; decide)]
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 376) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The execution loop returns the same error to the public wrapper. -/
theorem leaveFailedLoop
    (mapped : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop m)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (read : UserSpan p.readable sp 440) (failed : r 3 = btcdAMD64ErrorITabBase)
    (top : r 4 = sp + 384)
    (saved : readLE m (sp + 400) 8 = sp + 424)
    (link : readLE m (sp + 408) 8 = btcdAMD64ExecuteBase + 48) :
    RunToRet (some p) ⟨btcdAMD64ExecuteLoopBase + 31, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteBase + 48 ∧ t.regs 4 = sp + 416 ∧ t.regs 5 = sp + 424 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 3 ∧ t.regs 3 = r 1) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [ite_eq_left (by rw [failed]; decide)]
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 408) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
