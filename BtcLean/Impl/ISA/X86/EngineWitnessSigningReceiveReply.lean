import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveState

/-!
  # The empty-channel response

  Checked claims:
  * The empty operation supplies the zero flag. Its modeled
    no-growth return preserves the link and caller's frame.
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

/-- The nested receive and the fallback allocation use the same
return slot immediately below the serializer frame. -/
def poolSP : Word := serializerSP - 8

/-- A no-growth response uses the caller's measured link. The
private runtime stack may take arbitrary bytes below this word. -/
def receiveReply (scratch : Memory) (k : State) (ok : BitVec 8) : Option State :=
  if k.pc = btcdAMD64SelectRecvBase ∧ k.regs 4 = poolSP ∧
      readLE k.mem (k.regs 4) 8 = btcdAMD64TxEncodeBase + 120 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < (k.regs 4).toNat ∧
      k.regs 0 = serializerSP + 120 then
    some (resume k (ok.zeroExtend 64) (clobber k.mem scratch poolSP))
  else none

/-- A response is admitted only for the given private empty channel,
its actual nil destination, its initialized handle and a writable stack. -/
def Received (scratch : Memory) (k e : State) : Prop :=
  UserSpan (hashAccess permissions).writable 0x7000 (shaScratch poolSP) ∧
  ∃ ok, SerializerChannel.Receive k.mem btcdAMD64BinarySerializer
    (k.regs 0) (k.regs 3) none ok none ∧ receiveReply scratch k ok = some e

/-- The checked caller admits a valid empty-channel reply for each
choice of bytes in the private stack. -/
theorem ReceiveAt.answer (ask : ReceiveAt method y k) (scratch : Memory) :
    ∃ e, Received scratch k e := by
  obtain ⟨stack, _, thread, _⟩ := ask.call.caller
  refine ⟨resume k 0 (clobber k.mem scratch poolSP), writable (by decide) (by decide),
    0, ask.empty, ?_⟩
  unfold receiveReply
  exact ite_eq_left ⟨ask.call.pc, stack, ask.call.locals.1, thread,
    by rw [stack, thread, ask.guard]; decide, ask.call.dst⟩

/-- The empty operation forces a zero flag and pops the measured link. -/
theorem Received.failed (answer : Received scratch k e) :
    e = resume k 0 (clobber k.mem scratch poolSP) := by
  obtain ⟨_, ok, empty, reply⟩ := answer
  rw [empty.miss.2.2.1] at reply
  unfold receiveReply at reply
  split at reply
  · exact (Option.some.inj reply).symm
  contradiction

/-- No byte above or in the link word changes on the empty reply. -/
theorem Received.frame (answer : Received scratch k e) :
    Framed k.mem e.mem 0x7000 (shaScratch poolSP) := by
  rw [answer.failed]
  dsimp only [resume]
  exact clobber_frame k.mem scratch poolSP

/-- The modeled response preserves the loaded code and descriptor data. -/
theorem Received.kept (answer : Received scratch k e) :
    Core.Heap.Preserved live old 296 k.mem e.mem :=
  fun _ _ held gap => answer.frame _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
