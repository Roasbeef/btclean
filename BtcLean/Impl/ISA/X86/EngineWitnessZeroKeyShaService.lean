import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeySha

/-!
  # The empty Sum256 input on x86-64

  Both service domains share the linked SHA entry, the pushed
  return address and the same result, spill and scratch updates.
  The input length distinguishes them. The pointer may be nil.

  Checked claims:
  * The service responds exactly at this call site with length zero.
  * No state can receive both a positive-length and an empty response.
  * The empty key reaches the service with its measured pointer and
    capacity. The argument reads no input bytes.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer
open X86.Execute

namespace KeyHash

/-- On a zero-length Sum256 call at the measured site, return the same
digest and spill update with arbitrary callee scratch contents. -/
def zeroKeyShaReply (scratch : Memory) (u : State) : Option State :=
  if u.pc = btcdAMD64Sha256Base ∧
      readLE u.mem (u.regs 4) 8 = btcdAMD64Hash160Base + 48 ∧ u.regs 3 = 0 then
    some (resume u 0xdead (shaEffect scratch u))
  else none

/-- The empty-input reply requires the pinned PC, caller link and
length zero, and fixes every byte of the return given the scratch. -/
theorem zeroKeyShaReply_iff {scratch : Memory} {u back : State} :
    zeroKeyShaReply scratch u = some back ↔
      u.pc = btcdAMD64Sha256Base ∧
      readLE u.mem (u.regs 4) 8 = btcdAMD64Hash160Base + 48 ∧
      u.regs 3 = 0 ∧ back = resume u 0xdead (shaEffect scratch u) := by
  unfold zeroKeyShaReply
  split
  · rename_i h
    simp [h.1, h.2.1, h.2.2, eq_comm]
  rename_i h
  exact ⟨by simp, fun ⟨pc, link, zero, _⟩ => (h ⟨pc, link, zero⟩).elim⟩

/-- The positive-length primitive never answers an empty request. -/
theorem zeroKeyShaReply_disjoint {scratch : Memory} {u back : State}
    (served : zeroKeyShaReply scratch u = some back) (other : Memory) :
    shaReply other u = none := by
  have zero := (zeroKeyShaReply_iff.mp served).2.2.1
  simp [shaReply, zero]

end KeyHash

namespace WithWitness

open KeyHash

/-- The reached call supplies the original pointer and capacity with
zero length. Its memory argument is the empty byte list, and the
empty-input service therefore returns through the measured link. -/
theorem ReachedSha.emptyArguments {m scratch : Memory} {sig hash : List UInt8}
    {signature : Script.Token} {op : UInt8} {s u : State}
    (run : ReachedSha m sig hash signature ⟨op, []⟩ s u) :
    u.regs 0 = sliceBase 0xc000 signature.byteSize sig.length op ∧
    u.regs 1 = sliceCapacity signature.byteSize sig.length op ∧
    u.regs 3 = 0 ∧ ShaReply.argument u.mem (u.regs 0) (u.regs 3) = [] ∧
    zeroKeyShaReply scratch u = some (resume u 0xdead (shaEffect scratch u)) := by
  obtain ⟨_, _, _, _, _, call⟩ := run.path
  refine ⟨call.ptr, call.cap, call.len, ?_, zeroKeyShaReply_iff.mpr
    ⟨call.pc, call.link, call.len, rfl⟩⟩
  exact ShaReply.reads (bytes := []) call.len (by decide) run.input

end WithWitness
end BtcLean.Impl.ISA.X86.EngineWitness
