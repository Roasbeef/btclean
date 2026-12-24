import BtcLean.Impl.ISA.X86.VerifyPairExampleAllocations

/-!
  # Releasing all five x86-64 allocations

  The first header is released when the second payload arrives.
  The reader goes next. The verifier releases both payloads and
  then the larger array.

  Checked claims:
  * All five pointers follow from the actual allocation calls.
  * The five releases have the expected sizes, links and stack
    locations, and preserve their live regions.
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

variable {s t : State} {buf fresh ptr dest block addr cursor stop : Word}
  {rest : List UInt8}

/-- The second reader reuses its allocation. The first two stack
allocations still have the addresses from the checked calls. -/
theorem beforeGrowth (path : Eval.Payload.ReachedAppend permissions live respond
    coreAMD64EvalScriptBase 0x5300 sp low 0x6000 cursor stop buf fresh ptr dest 1 1 rest s t) :
    fresh = 0x5600 ∧ ptr = 0x5800 ∧ dest = 0x4900 := by
  obtain ⟨_, _, _, _, read, insert, _, _, _, _, _, _, _, _, branch, _, _⟩ := path
  rw [ite_eq_left (by decide : 1 ≤ (1 : Nat))] at branch
  obtain ⟨_, _, ⟨_, ⟨_, one, two⟩, _⟩, _⟩ := insert
  obtain ⟨slot, data⟩ := addresses small one two
  exact ⟨slot, data, branch.1.trans (readerAddress read)⟩

/-- Both insertions fix the payload addresses, the reader and the
larger array before any of these four objects are released. -/
theorem afterGrowth (path : Eval.Payload.ReachedPair permissions live respond
    0 0x5300 sp low 0x6000 cursor stop ptr dest block addr 1 1 rest s t) :
    ptr = 0x5800 ∧ dest = 0x4900 ∧ block = 0x29400 ∧ addr = 0x29600 := by
  obtain ⟨_, _, _, _, start, _, _, ⟨_, _, _, ⟨_, _, ⟨_, one, two⟩, _⟩, _⟩, _⟩ := path
  obtain ⟨_, data, reader⟩ := beforeGrowth start
  exact ⟨data, reader, addresses large one two⟩

/-- The first header is released with its original capacity of 24 bytes. -/
theorem releaseOld (keep : Word → Prop) (start : State) :
    StackCopy.ReleaseRuntime permissions keep respond coreAMD64StackCopyBase
      (low + 16) 0x5600 1 start := by
  rintro call ⟨_, pc, _, _, stack, _, _, link, _, ptr, _, size⟩
  refine ⟨_, ?_, resumed _ _ 0⟩
  simp only [respond, pc, stack, link, ptr, size]
  rfl

/-- The interpreter releases the one-byte reader at the linked return site. -/
theorem releaseReader (start : State) (cursor stop : Word) (rest : List UInt8) :
    Eval.Payload.PairCleanup permissions live respond 0 0x5300 sp low 0x6000
      cursor stop 1 1 rest start := by
  intro ptr dest block addr w _ path _ _ call request
  obtain ⟨_, rfl, _, _⟩ := afterGrowth path
  obtain ⟨_, pc, _, _, stack, _, _, link, _, buf, _, size⟩ := request
  refine ⟨_, ?_, resumed _ _ 0⟩
  simp only [respond, pc, stack, link, buf, size]
  rfl

/-- The verifier receives a response at each of the two one-byte
payload releases and at the final 48-byte array release. -/
theorem releases (start : State) :
    Verify.PairReleases permissions live respond coreAMD64VerifyScriptBase
      sp 0x29400 0x5800 0x29600 1 1 start := by
  refine ⟨?_, fun _ _ _ => ⟨?_, fun _ _ _ => ?_⟩⟩
  all_goals
    rintro _ call ⟨_, ⟨pc, _, stack, link, ptr, size, _⟩, _⟩
    refine ⟨_, ?_, resumed _ _ 0⟩
    change readLE call.mem (sp + 1864) 8 = _ at link
    simp only [respond, pc, stack, link, ptr, size]
    rfl

end BtcLean.Impl.ISA.X86.VerifyPairExample
