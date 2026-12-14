import BtcLean.Impl.ISA.RV64.ExecutePushLimit
import BtcLean.Impl.ISA.RV64.ExecuteOverReturn

/-!
  # The RV64 btcd Step stack-size error

  The dispatch returned nil. The next branch checks the sum of
  the two depths. An excess skips the opcode index update and
  constructs the error in the Step frame.

  Checked claims:
  * Depth 1,001 with an empty alternate stack reaches the mapped
    conversion trampoline with error 16 and its 38-byte string header.
  * The Step epilogue returns the copied error to the execution loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}

/-- The error code and string header are local to Step's frame. -/
def depthStores (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 224) 16) (sp + 232) 0x5a8a0e) (sp + 240) 38

/-- Each saved word outside the frame survives the three writes. -/
theorem depthStores_framed (m : Memory) (sp : Word) :
    Framed m (depthStores m sp) sp 256 :=
  Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl)))

/-- The error stores keep the return link and set the local error
to code 16 with the linked message address and size. -/
theorem depthStores_fields (m : Memory) (sp : Word) :
    readLE (depthStores m sp) sp 8 = readLE m sp 8 ∧
    Spend.ErrorAt (depthStores m sp) (sp + 224) 16 0x5a8a0e 38 := by
  constructor
  · have same : readLE (depthStores m sp) (sp + 0) 8 = readLE m (sp + 0) 8 := by
      simp (disch := decide) only [depthStores, DisjointRead.read_field]
    simpa using same
  simp (disch := decide) only [depthStores, Spend.ErrorAt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial


/-- At entry to convT, the type and local object identify the error
and the saved link returns to Step's stack-size branch. -/
def DepthRequest (m : Memory) (sp g : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64EngineStepBase + 1284 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 224 ∧ s.mem = depthStores m sp

/-- After dispatch of push 1,001, Step obtains both stack depths,
stores the error and calls convT through the linked trampoline. -/
theorem stackExcess (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (gap : DisjointRead sp 256 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 256 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm)
    (depth : readLE m (vm + 296) 8 = 1001) (empty : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 214, r, m⟩ (DepthRequest m sp (r 27)) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, saved, depth, empty]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := mapped.afterStore 8 16 (gap.storeField 224 8 (by decide))
  rv_block first
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have second := first.afterStore 8 0x5a8a0e (gap.storeField 232 8 (by decide))
  rv_block second
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have last := second.afterStore 8 38 (gap.storeField 240 8 (by decide))
  rv_block last
  have linked := (depthStores_framed _ sp).mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, top, rfl, rfl, ?_, rfl⟩
  simp [put_apply, top]

/-- Step returns false and the nonnil error interface with the data
pointer that convT supplied, restoring the caller's stack pointer. -/
theorem leaveDepthError (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64EngineStepBase + 1284, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 256 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
