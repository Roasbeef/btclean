import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceivePoolCall

/-!
  # The serializer byte allocation

  Checked claims:
  * The measured caller, size arguments and byte type supply
    a fresh eight-byte buffer through the scoped runtime reply.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)

/-- The eight bytes lie past the digest, table and channel handle.
They are disjoint from the active stack and all prior objects. -/
theorem scratchSpace :
    writerPtr.toNat + 32 ≤ SerializerChannel.channel.toNat ∧
    SerializerChannel.channel.toNat < buffer.toNat ∧
    Allocated (hashAccess permissions) (bufferKeep poolSP buffer) poolSP buffer 8 :=
  ⟨SerializerChannel.addresses.2.1, SerializerChannel.addresses.2.2.1,
    ⟨by decide, readable (by decide),
      interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by decide) (fun _ lo hi =>
      ⟨hi.trans_le (by decide),
        .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩⟩),
    by decide, separate (by decide) (by decide) (by decide)⟩

/-- The scoped no-growth byte allocator returns exactly the capacity
from the caller after checking the element stride and pointer prefix. -/
def scratchReply (scratch : Memory) (a : State) : Option State :=
  if a.pc = btcdAMD64MakeSliceBase ∧ a.regs 4 = poolSP ∧
      readLE a.mem (a.regs 4) 8 = btcdAMD64TxEncodeBase + 159 ∧
      a.regs 14 = 0x6000 ∧ (readLE a.mem (a.regs 14 + 16) 8).toNat < (a.regs 4).toNat ∧
      a.regs 0 = btcdAMD64ByteTypeBase ∧ readLE a.mem (a.regs 0) 8 = 1 ∧
      readLE a.mem (a.regs 0 + 8) 8 = 0 ∧ a.regs 3 = 8 ∧ a.regs 1 = 8 then
    some (resume a buffer (LegacyBuffer.clear (clobber a.mem scratch poolSP) buffer (a.regs 1)))
  else none

/-- The reply resumes the encoder with a nonempty, writable buffer. -/
structure ScratchGrant (scratch : Memory) (a b : State) : Prop where
  /-- The guard observes the measured arguments and link. -/
  reply : scratchReply scratch a = some b
  /-- The caller receives the ABI register and stack effects. -/
  caller : Next.Resumes (bufferKeep poolSP buffer) a b
  /-- The memory effects are confined to private stack and eight bytes. -/
  mem : b.mem = LegacyBuffer.clear (clobber a.mem scratch poolSP) buffer 8
  /-- The caller resumes at the next instruction. -/
  pc : b.pc = btcdAMD64TxEncodeBase + 159
  /-- AX gives the fresh backing storage. -/
  result : b.regs 0 = buffer
  /-- The byte area is disjoint from the active caller and prior allocations. -/
  fresh : Allocated (hashAccess permissions) (bufferKeep poolSP buffer) poolSP buffer 8
  /-- The allocator initializes all bytes to zero. -/
  zero : ∀ j : Nat, j < 8 → b.mem (buffer + word j) = 0
  /-- Every byte in the callee's scratch area is writable. -/
  stack : UserSpan (hashAccess permissions).writable 0x7000 (shaScratch poolSP)

/-- The linked request admits a fresh zero slice at every choice
of the allocator's private stack, independent of the receive. -/
theorem ScratchCall.grant (call : ScratchCall e a) (scratch : Memory) :
    ∃ b, ScratchGrant scratch a b := by
  obtain ⟨sp, _, thread, _⟩ := call.caller
  obtain ⟨typ, len, cap⟩ := call.args
  have info := call.images.info
  refine ⟨resume a buffer (LegacyBuffer.clear (clobber a.mem scratch poolSP) buffer 8),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, call.link, rfl, scratchSpace.2.2,
    fun j hj => LegacyBuffer.clear_byte j hj, writable (by decide) (by decide)⟩
  · unfold scratchReply
    rw [cap]
    exact ite_eq_left ⟨call.pc, sp, call.link, thread, by rw [thread, sp, call.guard]; decide,
      typ, by rw [typ, info.byteSize], by rw [typ, info.bytePtrs], len, rfl⟩
  intro addr alive
  have away : ¬ (addr - buffer).toNat < (8 : Word).toNat := by
    intro hit
    have here := scratchSpace.2.2.1.2.2.2 (addr - buffer).toNat hit
    rw [BitVec.ofNat_toNat, BitVec.add_comm] at here
    change ¬bufferKeep poolSP buffer (addr - buffer + buffer) at here
    rw [BitVec.sub_add_cancel] at here
    exact here alive
  simp only [resume, LegacyBuffer.clear, LegacyBuffer.replace, ite_eq_right away,
    clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
