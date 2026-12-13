import BtcLean.Impl.ISA.RV64.ExecuteObserve

/-!
  # Boxing the false stack result on RV64

  PopBool has returned false without an error. CheckErrorCondition
  now builds an ErrEvalFalse and converts it to an error interface.

  Checked claims:
  * The two linked tests select error 10 and its 44-byte message.
  * The condition check, execution loop and public wrapper return
    the two error words through three checked links.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm ra main : Word}

/-- The error object in the local condition frame. -/
def falseStores (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 24) 10) (sp + 32) 0x5ae763) (sp + 40) 44

/-- The three error stores preserve every read outside the frame. -/
theorem falseStores_framed (m : Memory) (sp : Word) :
    Framed m (falseStores m sp) sp 48 :=
  Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl)))

/-- The first slot is unchanged and the three words starting at
offset 24 contain ErrEvalFalse and its linked string header. -/
theorem falseStores_fields (m : Memory) (sp : Word) :
    readLE (falseStores m sp) sp 8 = readLE m sp 8 ∧
    Spend.ErrorAt (falseStores m sp) (sp + 24) 10 0x5ae763 44 := by
  constructor
  · have same : readLE (falseStores m sp) (sp + 0) 8 = readLE m (sp + 0) 8 := by
      simp (disch := decide) only [falseStores, DisjointRead.read_field]
    simpa using same
  simp (disch := decide) only [falseStores, Spend.ErrorAt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- The concrete runtime call at the final false test. -/
def FalseRequest (m : Memory) (sp g : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64CheckErrorConditionBase + 340 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 24 ∧ s.mem = falseStores m sp

/-- On a successful false pop the final check takes the rejection
branch and calls convT through its linked trampoline. -/
theorem requestFalse
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (safe : DisjointRead sp 48 btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 48 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 48) (align : sp.toNat % 8 = 0)
    (top : r 2 = sp) (no : r 10 = 0) (nil : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 282, r, m⟩
      (FalseRequest m sp (r 27)) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have first := mapped.afterStore 8 10 (safe.storeField 24 8 (by decide))
  rv_block first
  simp only [top, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have second := first.afterStore 8 0x5ae763 (safe.storeField 32 8 (by decide))
  rv_block second
  simp only [top, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := second.afterStore 8 44 (safe.storeField 40 8 (by decide))
  rv_block last
  have linked := (falseStores_framed m sp).mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, top, rfl, rfl, ?_, rfl⟩
  simp [put_apply, top]

/-- CheckErrorCondition returns the error table and boxed pointer. -/
theorem leaveFalse (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckErrorConditionBase + 340, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The execution loop forwards the final condition result. -/
theorem leaveLoop (mapped : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (ex : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64ExecuteLoopBase + 60, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The public wrapper forwards the result to the actual caller. -/
theorem leaveWrapper (mapped : Mapped btcdRV64ExecuteBase btcdRV64Execute m)
    (ex : TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64ExecuteBase + 60, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 16 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
