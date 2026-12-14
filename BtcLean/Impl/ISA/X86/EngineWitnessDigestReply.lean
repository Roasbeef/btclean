import BtcLean.Impl.ISA.Digest
import BtcLean.Impl.ISA.X86.EngineWitnessDigestCall
import BtcLean.Impl.ISA.X86.ExecuteHashInvoke

/-!
  # The x86-64 hash result allocation

  Checked claims:
  * The request uses the pinned 20-byte array and its byte element type.
  * The explicit runtime edge zeroes the fifth window's first twenty
    bytes and returns its address to opcodeHash160 at the saved link.
  * The constructor's four allocations and every earlier byte below
    the result object survive this response.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before)

/-- The runtime zeroes only the twenty bytes of the new array. -/
def zeroDigest (m : Memory) : Memory :=
  fun x => if (x - window 4).toNat < 20 then 0 else m x

/-- This allocation responds only at the hash caller's newobject link
with the pinned type pointer and size. -/
def digestReply (s : State) : Option State :=
  if s.pc = btcdAMD64NewObjectBase ∧
      readLE s.mem (s.regs 4) 8 = btcdAMD64OpcodeHash160Base + 78 ∧
      s.regs 0 = btcdAMD64DigestTypeBase ∧ readLE s.mem (s.regs 0) 8 = 20 then
    some (resume s (window 4) (zeroDigest s.mem))
  else none

/-- The result occupies a fresh readable and writable allocation
outside the caller's frame and the previous four objects. -/
theorem digestSpace : Allocated permissions (prior 4) (hashFrame + 288) (window 4) 20 := by
  have lower : Before (prior 4) 4 := fun _ bound => bound
  have fresh := allocate (n := 20) lower (by decide) (by decide)
  exact ⟨fresh.1, fresh.2.1, fresh.2.2.1, separate (by decide) (by decide) (by decide)⟩

/-- All twenty bytes in the new object are initially zero. -/
theorem zeroDigest_at (m : Memory) (j : Nat) (hj : j < 20) :
    zeroDigest m (window 4 + word j) = 0 := by
  unfold zeroDigest
  apply ite_eq_left
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- Resuming after newobject preserves the stack, code and earlier objects. -/
theorem digestResumes (s : State) :
    Next.Resumes (prior 4) s (resume s (window 4) (zeroDigest s.mem)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro x hx
  apply ite_eq_right
  intro hit
  have fresh := digestSpace.1.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at fresh
  exact fresh hx

/-- The linked request and the explicit reply agree on the type, size,
destination, saved link and memory effect. -/
structure DigestReply (out back : State) : Prop where
  /-- The actual argument describes the pinned byte array. -/
  info : DigestInfo out.mem (out.regs 0) btcdAMD64ByteTypeBase
  /-- The complete array descriptor is readable. -/
  desc : UserSpan permissions.readable (out.regs 0) 72
  /-- The referenced byte descriptor prefix is readable. -/
  elem : UserSpan permissions.readable btcdAMD64ByteTypeBase 24
  /-- The allocator's saved link is readable. -/
  link : UserSpan permissions.readable (out.regs 4) 8
  /-- The concrete controlled response is defined at this request. -/
  reply : digestReply out = some back
  /-- The modeled return has the ordinary btcd runtime ABI. -/
  abi : Next.Resumes (prior 4) out back
  /-- The allocation has permissions and is fresh for the old objects. -/
  alloc : Allocated permissions (prior 4) (out.regs 4) (back.regs 0) 20
  /-- RAX points to this caller's result region. -/
  pointer : back.regs 0 = window 4
  /-- The reply changes memory only by zeroing that region. -/
  written : back.mem = zeroDigest out.mem

/-- The two loaded type descriptors and the actual request determine
the allocator reply regardless of the surrounding memory. -/
theorem RequestAt.respondWith
    (run : RequestAt m i sig h signature key v out)
    (types :
      Loaded live old m btcdAMD64DigestTypeBase btcdAMD64DigestType
        (UserSpan permissions.readable btcdAMD64DigestTypeBase btcdAMD64DigestType.size) ∧
      Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
        (UserSpan permissions.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size)) :
    ∃ back, DigestReply out back := by
  have req := run.2.1
  have array := types.1.after run.2.2.1
  have byte := types.2.after run.2.2.1
  have typ := DigestInfo.amd64 array.1 byte.1
  have arg : out.regs 0 = btcdAMD64DigestTypeBase := req.arg
  refine ⟨resume out (window 4) (zeroDigest out.mem), ?_, ?_, ?_, ?_, ?_,
    digestResumes out, ?_, rfl, rfl⟩
  · rw [arg]
    exact typ
  · rw [arg]
    exact array.2.1
  · exact byte.2.1
  · rw [req.top]
    exact readable (by decide)
  · apply ite_eq_left
    exact ⟨req.pc, run.2.2.2.2.1, arg, by rw [arg, typ.size]⟩
  · rw [req.top]
    exact digestSpace

/-- The allocator recognizes the real caller and supplies a fresh object
using the descriptors read from its actual memory. -/
theorem RequestAt.respondToHash
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true)
    (run : RequestAt (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key v out) :
    ∃ back, DigestReply out back :=
  run.respondWith (DigestLayout.types ok)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
