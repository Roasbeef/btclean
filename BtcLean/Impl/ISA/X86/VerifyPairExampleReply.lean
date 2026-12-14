import BtcLean.Impl.ISA.X86.VerifyPairExampleRegions

/-!
  # The x86-64 allocator for two one-byte pushes

  Both payload requests use the same size and return link. The
  allocator records the previous header size in one private byte.
  The reader and all releases leave memory unchanged.

  Checked claims:
  * An allocator response writes only the private byte, and only
    a request for 24 or 48 header bytes can change it.
  * The checked client steps preserve the recorded size.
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

/-- A header allocation records its size outside the client's memory. -/
def reserve (s : State) (ptr : Word) : State :=
  { resume s ptr with
    mem := fun x => if x = tag then (s.regs 7).truncate 8 else s.mem x }

/-- Dispatch on the pushed link, stack and requested size. Both
single-byte data calls consult the last header size. -/
def allocation (s : State) : Option State :=
  let link := readLE s.mem (s.regs 4) 8
  if s.regs 4 = sp - 96 - 8 ∧ link = coreAMD64GetOpBase + 409 then
    some (resume s (readerPtr (s.regs 7)))
  else if s.regs 4 = low + 16 ∧ link = coreAMD64StackCopyBase + 540 then
    if s.regs 7 = 24 then some (reserve s 0x5600)
    else if s.regs 7 = 48 then some (reserve s 0x9400)
    else none
  else if s.regs 4 = low + 16 ∧ link = coreAMD64StackCopyBase + 206 ∧ s.regs 7 = 1 then
    if s.mem tag = 24 then some (resume s 0x5800)
    else if s.mem tag = 48 then some (resume s 0x9600)
    else none
  else none

/-- The reply accepts only the five release requests of this execution.
The first header goes before the reader and the two payloads precede
the final header array. -/
def respond (s : State) : Option State :=
  let link := readLE s.mem (s.regs 4) 8
  if s.pc = coreAMD64OperatorNewBase then allocation s
  else if s.pc = coreAMD64SizedDeleteBase ∧
      ((s.regs 4 = low + 16 ∧ link = coreAMD64StackCopyBase + 433 ∧
        s.regs 7 = 0x5600 ∧ s.regs 6 = 24) ∨
       (s.regs 4 = sp - 8 ∧ link = coreAMD64EvalScriptBase + 1438 ∧
        s.regs 7 = 0x4900 ∧ s.regs 6 = 1) ∨
       (s.regs 4 = sp + 1864 ∧ link = coreAMD64VerifyScriptBase + 798 ∧
        (s.regs 7 = 0x5800 ∨ s.regs 7 = 0x9600) ∧ s.regs 6 = 1) ∨
       (s.regs 4 = sp + 1864 ∧ link = coreAMD64VerifyScriptBase + 836 ∧
        s.regs 7 = 0x9400 ∧ s.regs 6 = 48)) then
    some (resume s 0)
  else none

variable {s t : State} {keep : Word → Prop}

/-- Every ordinary return pops the saved link and preserves all live bytes. -/
theorem resumed (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (resume s ptr) := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
  intro j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [resume, put_apply, ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j ≠ 4)]

/-- A header allocation preserves any live set excluding the private byte. -/
theorem reserved (outside : ¬keep tag) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (reserve s ptr) := by
  refine ⟨rfl, rfl, rfl, (resumed keep s ptr).2.2.2.1, ?_⟩
  intro x hx
  exact ite_eq_right (show x ≠ tag from fun eq => outside (eq ▸ hx))

/-- A response can change memory only at the private byte on a reached
header allocation. The byte records the requested size. -/
theorem allocatorWrites (reply : respond s = some t) {x : Word} (diff : t.mem x ≠ s.mem x) :
    s.pc = coreAMD64OperatorNewBase ∧ s.regs 4 = low + 16 ∧
    readLE s.mem (s.regs 4) 8 = coreAMD64StackCopyBase + 540 ∧
    (s.regs 7 = 24 ∨ s.regs 7 = 48) ∧ x = tag ∧ t.mem x = (s.regs 7).truncate 8 := by
  unfold respond allocation at reply
  dsimp only at reply
  split_ifs at reply <;> cases reply
  all_goals try exact (diff rfl).elim
  all_goals
    have eq : x = tag := by
      by_contra ne
      exact diff (ite_eq_right ne)
    simp only [reserve, eq, ↓reduceIte]
    tauto

/-- The size remains unchanged on every checked client path. -/
theorem tagFrame (trace : CheckedTrace permissions s t) : t.mem tag = s.mem tag :=
  trace.frame privateTag.2

end BtcLean.Impl.ISA.X86.VerifyPairExample
