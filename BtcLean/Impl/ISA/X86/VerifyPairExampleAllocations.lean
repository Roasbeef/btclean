import BtcLean.Impl.ISA.X86.VerifyPairExampleReply

/-!
  # The five x86-64 allocation responses

  The copied item has one byte in each insertion. The pushed
  link distinguishes the data request from the header request.
  The preceding header width distinguishes the two data requests.

  Checked claims:
  * The reader request on this path receives the one-byte buffer.
  * A 24-byte or 48-byte allocation fixes the location and tag
    of the following data allocation.
  * Both insertions satisfy the actual stack helper contracts.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)
open Eval.Payload (withBuffer withStack appending)
open StackCopy (withHeader DataAllocation)
open Tokenizer (word)
open VerifyWitness (resume)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {s t u : State} {keep more : Word → Prop} {buf fresh ptr : Word}

private theorem readAt (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = sp - 96 - 8)
    (link : readLE s.mem (sp - 96 - 8) 8 = coreAMD64GetOpBase + 409) :
    respond s = some (resume s (readerPtr (s.regs 7))) := by
  simp only [respond, pc, ↓reduceIte, allocation, top, link, and_self]

/-- The allocation response supplies fresh storage for every size
allowed by the reader, and keeps the live caller state. -/
theorem runtime (start : State) :
    Eval.Payload.Runtime permissions live respond coreAMD64EvalScriptBase sp low start := by
  intro call _ pc _ top link n _ bound arg
  refine ⟨_, readAt pc top link, resumed _ _ _, ?_⟩
  change DataAllocation live permissions (readerPtr (call.regs 7)) n
  rw [arg]
  exact reader n bound

/-- A checked one-byte reader allocation returns the replay pointer. -/
theorem readerAddress (path : Eval.Payload.Allocated permissions live respond
    coreAMD64EvalScriptBase sp low buf 1 s t) : buf = 0x4900 := by
  obtain ⟨call, back, _, pc, _, _, top, link, arg, reply, _, value, _⟩ := path
  rw [readAt pc top link, arg, Option.some.injEq] at reply
  subst back
  exact value.symm

/-- A header request determines both the header and payload addresses. -/
def Layout (size slots data : Word) : Prop :=
  (size = 24 ∧ slots = 0x5600 ∧ data = 0x5800) ∨
  (size = 48 ∧ slots = 0x29400 ∧ data = 0x29600)

variable {size slots data : Word}

private theorem headerAt (h : Layout size slots data)
    (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = low + 16)
    (link : readLE s.mem (low + 16) 8 = coreAMD64StackCopyBase + 540)
    (arg : s.regs 7 = size) : respond s = some (reserve s slots) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [respond, allocation, pc, top, link, arg, and_self, ↓reduceIte]
    rfl

private theorem dataAt (h : Layout size slots data)
    (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = low + 16)
    (link : readLE s.mem (low + 16) 8 = coreAMD64StackCopyBase + 206)
    (arg : s.regs 7 = 1) (last : s.mem tag = size.truncate 8) :
    respond s = some (resume s data) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [respond, allocation, pc, top, link, arg, last, and_self, ↓reduceIte]
    rfl

/-- The checked continuation from a header reply retains the header
pointer as the returned allocation and cannot change the private tag. -/
theorem headerAddress (h : Layout size slots data)
    (path : ViaNew permissions keep respond coreAMD64OperatorNewBase
      (coreAMD64StackCopyBase + 540) (low + 16) size fresh s t) :
    fresh = slots ∧ t.mem tag = size.truncate 8 := by
  obtain ⟨call, back, _, pc, _, _, top, link, arg, reply, _, value, trace⟩ := path
  rw [headerAt h pc top link arg, Option.some.injEq] at reply
  subst back
  refine ⟨value.symm, (tagFrame trace).trans ?_⟩
  simp only [reserve, ↓reduceIte, arg]

/-- The tag from the preceding header identifies both pointers after
any two matching allocation calls. -/
theorem addresses (h : Layout size slots data)
    (first : ViaNew permissions keep respond coreAMD64OperatorNewBase
      (coreAMD64StackCopyBase + 540) (low + 16) size fresh s t)
    (next : ViaNew permissions more respond coreAMD64OperatorNewBase
      (coreAMD64StackCopyBase + 206) (low + 16) 1 ptr t u) :
    fresh = slots ∧ ptr = data := by
  obtain ⟨slot, last⟩ := headerAddress h first
  obtain ⟨call, back, trace, pc, _, _, top, link, arg, reply, _, value, _⟩ := next
  rw [dataAt h pc top link arg ((tagFrame trace).trans last), Option.some.injEq] at reply
  subst back
  exact ⟨slot, value.symm⟩

/-- The first insertion uses a 24-byte header and a one-byte payload. -/
theorem small : Layout 24 0x5600 0x5800 := .inl ⟨rfl, rfl, rfl⟩

/-- The second insertion uses a 48-byte array and a separate one-byte payload. -/
theorem large : Layout 48 0x29400 0x29600 := .inr ⟨rfl, rfl, rfl⟩

/-- The first stack copy receives the reserved header and payload. -/
theorem allocations (start : State) : Eval.Payload.Allocations permissions live respond
    coreAMD64EvalScriptBase sp low 1 start := by
  intro buf s path _ _
  rw [readerAddress path]
  constructor
  · intro call _ pc _ _ top _ link arg
    exact ⟨_, headerAt small pc top link arg, reserved tagOutside.1 _ _, header⟩
  intro fresh mid call before _ trace pc _ _ top _ link arg _ _
  obtain ⟨slot, last⟩ := headerAddress small before
  rw [slot]
  exact ⟨_, dataAt small pc top link arg ((tagFrame trace).trans last), resumed _ _ _, payload⟩

/-- The second helper can allocate the larger array and new byte.
The one-byte copy needs no library response. -/
theorem growth (start : State) : StackCopy.GrowthRuntime permissions prior respond
    0 0x5300 (low + 16) 1 1 start := by
  refine ⟨?_, ?_, fun many => False.elim (by omega)⟩
  · intro call _ pc _ _ top _ link arg
    exact ⟨_, headerAt large pc top link arg, reserved tagOutside.2 _ _, array⟩
  intro fresh mid before _ call trace pc _ _ stack _ link arg
  obtain ⟨slot, last⟩ := headerAddress large before
  rw [slot]
  exact ⟨_, dataAt large pc stack link arg ((tagFrame trace).trans last), resumed _ _ _, top⟩

end BtcLean.Impl.ISA.X86.VerifyPairExample
