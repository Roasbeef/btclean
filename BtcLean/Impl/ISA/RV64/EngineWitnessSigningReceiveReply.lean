import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReceiveState

/-!
  # The scoped nonblocking receive response on RV64

  Checked claims:
  * A private empty pool gives a zero byte at the linked return.
  * The response may replace every private stack byte below the caller link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- A no-growth runtime call can use private stack up to the saved
encoder link. It does not consume any byte of the caller's frame. -/
def serializerPrivate (scratch m : Memory) : Memory :=
  fun x => if (x - 0x7000).toNat < serializerSP.toNat - 0x7000 then scratch x else m x

/-- A private stack replacement preserves every disjoint read. -/
theorem serializerPrivate_frame :
    Framed m (serializerPrivate scratch m) 0x7000 (serializerSP.toNat - 0x7000) := by
  intro x n gap
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun k hk => gap k (by omega))]
    simp only [serializerPrivate, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- This external service returns through the actual link on a
non-growing stack. The channel contract determines the result byte. -/
def receiveReply (scratch : Memory) (k : State) (ok : BitVec 8) : Option State :=
  if k.pc = btcdRV64SelectRecvBase ∧ k.regs 1 = btcdRV64TxEncodeBase + 92 ∧
      k.regs 2 = serializerSP ∧ k.regs 27 = 0x6000 ∧
      (readLE k.mem (k.regs 27 + 16) 8).toNat < (k.regs 2).toNat ∧
      k.regs 10 = serializerSP + 128 then
    some (resume k (ok.zeroExtend 64) (serializerPrivate scratch k.mem))
  else none

/-- The argument words describe the empty private channel and its
nil destination. The response admits any writable private scratch. -/
def Received (scratch : Memory) (k e : State) : Prop :=
  Span permissions.writable 0x7000 (serializerSP.toNat - 0x7000) ∧
  ∃ ok, SerializerChannel.Receive k.mem btcdRV64BinarySerializer
    (k.regs 10) (k.regs 11) none ok none ∧ receiveReply scratch k ok = some e

/-- The selected receive admits the empty response at each scratch choice. -/
theorem ReceiveAt.answer (ask : ReceiveAt method g k) (scratch : Memory) :
    ∃ e, Received scratch k e := by
  refine ⟨resume k 0 (serializerPrivate scratch k.mem),
    writable (by decide) (by decide), 0, ask.empty, ?_⟩
  obtain ⟨stack, thread⟩ := ask.call.caller
  unfold receiveReply
  exact ite_eq_left ⟨ask.call.pc, ask.call.link, stack, thread,
    by rw [stack, thread, ask.guard]; decide, ask.call.dst⟩

/-- Every reply allowed by the empty pool has the zero flag. -/
theorem Received.failed (answer : Received scratch k e) :
    e = resume k 0 (serializerPrivate scratch k.mem) := by
  obtain ⟨_, ok, pool, reply⟩ := answer
  rw [pool.miss.2.2.1] at reply
  unfold receiveReply at reply
  split at reply
  · exact (Option.some.inj reply).symm
  contradiction

/-- Caller memory, including the three zero destination words,
is unchanged by the miss. -/
theorem Received.frame (answer : Received scratch k e) :
    Framed k.mem e.mem 0x7000 (serializerSP.toNat - 0x7000) := by
  rw [answer.failed]
  dsimp only [resume]
  exact serializerPrivate_frame (m := k.mem) (scratch := scratch)

/-- The runtime's private stack preserves the installed code and data. -/
theorem Received.kept (answer : Received scratch k e) :
    Core.Heap.Preserved live old 296 k.mem e.mem :=
  fun _ _ held gap => answer.frame _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
