import BtcLean.Impl.ISA.X86.ExecuteObserve

/-!
  # Returning ErrEvalFalse on x86-64

  A false Boolean from PopBool with no pop error selects the
  ErrEvalFalse branch. The linked condition check boxes the three
  words and returns the error interface. The loop and public wrapper
  forward the two result registers unchanged.

  Checked claims:
  * The condition call supplies code 10, the linked message
    pointer and the message length of 44 bytes to convT.
  * The condition, loop and wrapper epilogues pop the three saved
    base pointers and return to the actual stack links.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs bp ra : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The three local error words and the call to convT overwrite
the old PopBool link and three condition scratch slots. -/
def falseStores (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 344) 10) (sp + 352) 0xad607b)
    (sp + 360) 44) (sp + 320) (btcdAMD64CheckErrorConditionBase + 381)

/-- The four stores remain inside the execution frame. -/
theorem falseStores_framed (m : Memory) (sp : Word) :
    Framed m (falseStores m sp) sp 440 := by
  unfold falseStores
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The local error and link identify ErrEvalFalse and the actual
continuation after the conversion call. -/
theorem falseStores_fields (m : Memory) (sp : Word) :
    readLE (falseStores m sp) (sp + 320) 8 = btcdAMD64CheckErrorConditionBase + 381 ∧
    Spend.ErrorAt (falseStores m sp) (sp + 344) 10 0xad607b 44 := by
  simp (disch := decide) only [Spend.ErrorAt, falseStores, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- The reached helper receives a local error object and the type
descriptor from the linked error table. -/
def FalseRequest (m : Memory) (sp fs g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp + 320 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
  s.regs 3 = sp + 344 ∧ s.mem = falseStores m sp

/-- False with a nil pop error takes the ErrEvalFalse branch and
calls the linked conversion address with a three-word value. -/
theorem requestFalse
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (safe : DisjointRead sp 440 btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (write : UserSpan p.writable sp 440) (top : r 4 = sp + 328)
    (lo : r 46 = 0) (hi : r 47 = 0) (no : r 0 = 0) (nil : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64CheckErrorConditionBase + 314, r, f, m, fs⟩
      (FalseRequest m sp fs (r 14)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  iterate 3
    simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
    x86_execute_store mapped safe write
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, lo, hi, rfl,
    rfl, rfl⟩
  dsimp only
  decide

/-- The final check returns the linked error table and boxed data. -/
theorem leaveFalse
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 328)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 56) :
    RunToRet (some p) ⟨btcdAMD64CheckErrorConditionBase + 381, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 56 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CheckErrorConditionBase
        btcdAMD64CheckErrorCondition.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 376) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The execution loop forwards the error interface to the wrapper. -/
theorem leaveLoop
    (mapped : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop m)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 384)
    (saved : readLE m (sp + 400) 8 = sp + 424)
    (link : readLE m (sp + 408) 8 = btcdAMD64ExecuteBase + 48) :
    RunToRet (some p) ⟨btcdAMD64ExecuteLoopBase + 56, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteBase + 48 ∧ t.regs 4 = sp + 416 ∧ t.regs 5 = sp + 424 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 408) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The public wrapper forwards both result registers to its caller. -/
theorem leaveWrapper
    (mapped : Mapped btcdAMD64ExecuteBase btcdAMD64Execute m)
    (ex : UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 416)
    (saved : readLE m (sp + 424) 8 = bp)
    (link : readLE m (sp + 432) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64ExecuteBase + 48, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 440 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 432) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
