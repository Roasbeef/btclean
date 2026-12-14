import BtcLean.Impl.ISA.RV64.VerifyPairExampleFresh

/-!
  # Reader and array allocation at the RV64 call sites

  The reader starts with a null buffer. The first stack allocation
  asks for 24 bytes and the second asks for 48. Only the allocator
  can observe the recorded size between an array request and its
  associated one-byte payload request.

  Checked claims:
  * The reader receives fresh storage and preserves the caller frame.
  * The array link and size fix the returned pointer and private tag.
  * The tag selects the corresponding payload address.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

open Eval.Numeric (ViaNew)
open VerifyWitness (allocate)
open Tokenizer (word)

variable {s t u : State} {keep : Word → Prop} {ptr size : Word}

/-- A payload or reader response preserves all caller registers
required by the ABI and the whole memory. -/
theorem allocated (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (allocate s ptr) := by
  refine ⟨rfl, ?_, fun _ _ => rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp [allocate, put, show j ≠ 10 by omega]

/-- A header allocation changes only the tag beyond the client frame. -/
theorem reserved (s : State) (ptr : Word) (privateTag : ¬keep tag) :
    GetOp.Resumes keep s (reserve s ptr) := by
  refine ⟨rfl, (allocated keep s ptr).2.1, ?_⟩
  intro a held
  have ne : a ≠ tag := by intro eq; subst a; exact privateTag held
  exact ite_eq_right ne

/-- The reader allocation always resumes at its link with fresh
storage. The initial null buffer needs no release. -/
theorem readerRuntime (s : State) :
    Eval.Payload.Runtime permissions live respond coreRV64EvalScriptBase (child sp) s := by
  intro call _ pc _ stack link n _ bound size
  refine ⟨allocate call (readerPtr (word n)), ?_, allocated .., readerSpace bound, ?_⟩
  · rw [allocateAt pc stack, allocation, link, size]
    rfl
  intro _ _ nonzero
  exact (nonzero rfl).elim

/-- The actual one-byte read must have received the replay address. -/
theorem readerAddress
    (h : Eval.Payload.Allocated permissions live respond coreRV64EvalScriptBase
      (child sp) ptr 1 s t) :
    ptr = 0x5000 := by
  obtain ⟨call, back, _, pc, _, _, stack, link, size, reply, _, value, _⟩ := h
  rw [allocateAt pc stack, allocation, link, size] at reply
  have eq : back = allocate call 0x5000 := (Option.some.inj reply).symm
  subst back
  exact value.symm

/-- The first request allocates the one-entry array. The second
request allocates space for the old and new entries. -/
def headerPtr (size : Word) : Word := if size = 24 then 0x5600 else 0x9400

/-- Only the two requested header sizes select an array response. -/
theorem headerReply (pc : s.pc = coreRV64OperatorNewBase)
    (stack : s.regs 2 = child sp + -112) (link : s.regs 1 = coreRV64StackCopyBase + 446)
    (arg : s.regs 10 = size) (valid : size = 24 ∨ size = 48) :
    respond s = some (reserve s (headerPtr size)) := by
  rw [allocateAt pc stack, allocation, link, arg]
  rcases valid with rfl | rfl <;> rfl

/-- The trace after an array allocation preserves the header size
tag, even if it changes all permitted client memory. -/
theorem headerAddress
    (h : ViaNew permissions keep respond coreRV64OperatorNewBase (coreRV64StackCopyBase + 446)
      (child sp + -112) size ptr s t) (valid : size = 24 ∨ size = 48) :
    ptr = headerPtr size ∧ t.mem tag = size.truncate 8 := by
  obtain ⟨call, back, _, pc, _, _, stack, link, arg, reply, _, value, rest⟩ := h
  rw [headerReply pc stack link arg valid] at reply
  cases Option.some.inj reply
  refine ⟨value.symm, ?_⟩
  rw [tagFrame rest]
  simp [reserve, arg]

/-- Payloads receive distinct storage according to the most recent array request. -/
def dataPtr (size : Word) : Word := if size = 24 then 0x5800 else 0x9600

/-- The payload request uses the protected tag even though both
payload sizes and return links coincide. -/
theorem dataReply (pc : s.pc = coreRV64OperatorNewBase)
    (stack : s.regs 2 = child sp + -112) (link : s.regs 1 = coreRV64StackCopyBase + 152)
    (arg : s.regs 10 = 1) (mark : s.mem tag = size.truncate 8) (valid : size = 24 ∨ size = 48) :
    respond s = some (allocate s (dataPtr size)) := by
  rw [allocateAt pc stack, allocation, link, arg, mark]
  rcases valid with rfl | rfl <;> rfl

/-- The payload allocation path identifies the returned storage
from the tag at the preceding header return. -/
theorem dataAddress (mark : s.mem tag = size.truncate 8) (valid : size = 24 ∨ size = 48)
    (h : ViaNew permissions keep respond coreRV64OperatorNewBase (coreRV64StackCopyBase + 152)
      (child sp + -112) 1 ptr s t) :
    ptr = dataPtr size := by
  obtain ⟨call, back, path, pc, _, _, stack, link, arg, reply, _, value, _⟩ := h
  rw [dataReply pc stack link arg ((tagFrame path).trans mark) valid] at reply
  cases Option.some.inj reply
  exact value.symm

end BtcLean.Impl.ISA.RV64.VerifyPairExample
