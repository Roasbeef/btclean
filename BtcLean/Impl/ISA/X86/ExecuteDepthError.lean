import BtcLean.Impl.ISA.X86.ExecuteOverCount

/-!
  # The x86-64 Step branch at depth 1,001

  Step checks both depths after a successful opcode. On the first
  excess it writes the error in its own frame before incrementing
  the engine ordinal. The call pushes a separate return link.

  Checked claims:
  * With 1,001 main items and no alternate items, Step calls convT
    with error 16 and the linked 38-byte message header.
  * The checked return restores the caller's frame pointer and
    passes the copied error to the execution loop.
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

/-- Step prepares a local error and a return link below the
saved caller slots. The type is the one in the linked itab. -/
def DepthRequest (m : Memory) (sp fs g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp + 120 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
  s.regs 3 = sp + 336 ∧ Framed m s.mem sp 368 ∧
  readLE s.mem (sp + 120) 8 = btcdAMD64EngineStepBase + 1839 ∧
  Spend.ErrorAt s.mem (sp + 336) 16 0xad0283 38

/-- A nil opcode error and depths 1,001 and zero take the
stack-error branch before the next ordinal update. -/
theorem stackExcess (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (frame : UserSpan p.readable sp 440) (write : UserSpan p.writable sp 440)
    (apart : DisjointRead sp 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable vm 440)
    (top : r 4 = sp + 128) (nil : r 0 = 0) (saved : readLE m (sp + 384#64) 8 = vm)
    (main : readLE m (vm + 296) 8 = 1001) (empty : readLE m (vm + 328) 8 = 0)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 331, r, f, m, fs⟩
      (DepthRequest m sp fs (r 14)) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, saved, main, empty]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_execute_store mapped apart write
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  x86_execute_store mapped apart write
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  x86_execute_store mapped apart write
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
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

/-- Step returns false and the converted error interface to the
execution loop through the saved return link. -/
theorem leaveDepthError (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 128)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31) :
    RunToRet (some p) ⟨btcdAMD64EngineStepBase + 1839, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 376) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
