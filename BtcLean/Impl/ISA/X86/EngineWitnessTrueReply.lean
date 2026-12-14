import BtcLean.Impl.ISA.TrueInfo
import BtcLean.Impl.ISA.X86.EngineWitnessEqualCompared
import BtcLean.Impl.ISA.X86.ExecuteEqualStore

/-!
  # The one-byte allocation on the x86-64 match branch

  Checked claims:
  * The linked request and saved +142 return address select a
    single fresh byte, initially zero, at window six.
  * The earlier objects and spill locations survive the response.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before)

/-- Only the reached allocator call with the pinned one-byte array
descriptor and size one receives a response. -/
def trueReply (s : State) : Option State :=
  if s.pc = btcdAMD64NewObjectBase ∧
      readLE s.mem (s.regs 4) 8 = btcdAMD64OpcodeEqualBase + 142 ∧
      s.regs 0 = btcdAMD64TrueTypeBase ∧ readLE s.mem (s.regs 0) 8 = 1 then
    some (resume s (window 6) (storeLE 1 s.mem (window 6) 0))
  else none

/-- The single allocated byte has read and write permission and
is disjoint from the caller frame and all six preceding windows. -/
theorem trueSpace :
    Allocated permissions (prior 6) (equalFrame + 288) (window 6) 1 := by
  have lower : Before (prior 6) 6 := fun _ bound => bound
  have fresh := allocate (n := 1) lower (by decide) (by decide)
  exact ⟨fresh.1, fresh.2.1, fresh.2.2.1, separate (by decide) (by decide) (by decide)⟩

/-- The modeled runtime returns the fresh byte in RAX and preserves
the active Go stack and the six earlier windows. -/
theorem trueResumes (s : State) :
    Next.Resumes (prior 6) s (resume s (window 6) (storeLE 1 s.mem (window 6) 0)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro x hx
  change storeLE 1 s.mem (window 6) 0 x = _
  apply ite_eq_right
  intro hit
  have fresh := trueSpace.1.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at fresh
  exact fresh hx

/-- A real allocation request with both type descriptors reaches
the explicit fresh byte response with the expected Go ABI. -/
structure TrueReply (s t : State) : Prop where
  /-- The allocator symbol is loaded at the request. -/
  image : Loaded live old s.mem btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan permissions.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The array describes one byte of non-pointer data. -/
  info : TrueInfo s.mem (s.regs 0) btcdAMD64ByteTypeBase
  /-- The actual array descriptor can be read. -/
  desc : UserSpan permissions.readable (s.regs 0) 72
  /-- Its byte descriptor can be read. -/
  elem : UserSpan permissions.readable btcdAMD64ByteTypeBase 24
  /-- The return slot is readable. -/
  link : UserSpan permissions.readable (s.regs 4) 8
  /-- The concrete response is determined by the actual request. -/
  reply : trueReply s = some t
  /-- The runtime preserves the earlier storage and resumes at the link. -/
  abi : Next.Resumes (prior 6) s t
  /-- The one-byte allocation is available for the checked store. -/
  alloc : Allocated permissions (prior 6) (s.regs 4) (t.regs 0) 1
  /-- The returned pointer is the start of the last window. -/
  pointer : t.regs 0 = window 6
  /-- The fresh byte is zeroed by allocation. -/
  written : t.mem = storeLE 1 s.mem (window 6) 0

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
