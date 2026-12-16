import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferSent

/-!
  # The external RV64 nonblocking send on the private pool

  Checked claims:
  * The guarded response stores the actual eight-byte buffer on the empty channel.
  * Its independent private stack leaves the enclosing closure link intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- This external channel service returns through the incoming link.
The non-growing branch uses only private stack below the release frame. -/
def sendReply (scratch : Memory) (s : State) (ok : BitVec 8) : Option State :=
  if s.pc = btcdRV64SelectSendBase ∧ s.regs 1 = btcdRV64TxEncodeDeferBase + 52 ∧
      s.regs 2 = releaseSP ∧ s.regs 27 = 0x6000 ∧
      (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat ∧
      s.regs 11 = releaseSP + 24 then
    some (resume s (ok.zeroExtend 64) (streamPrivate releaseSP scratch s.mem))
  else none

/-- The external response requires the actual linked helper, a readable
source triple and writable private stack. The same channel that supplied
no buffer accepts this one on the empty, private-pool branch. -/
def Sent (scratch : Memory) (s t : State) : Prop :=
  Loaded live old s.mem btcdRV64SelectSendBase btcdRV64SelectSend
    (TextAccess permissions btcdRV64SelectSendBase btcdRV64SelectSend.size) ∧
  Span permissions.readable (s.regs 11) 24 ∧
  Span permissions.writable 0x7000 (releaseSP.toNat - 0x7000) ∧
  ∃ ok, SerializerChannel.Send s.mem btcdRV64BinarySerializer
    (s.regs 11) (s.regs 10) none ok (some buffer) ∧ sendReply scratch s ok = some t

/-- The actual measured request admits the successful channel response
with arbitrary lower private stack contents. -/
theorem ReleaseRequest.answer (req : ReleaseRequest baseMem method prior s) (scratch : Memory) :
    ∃ t, Sent scratch s t := by
  refine ⟨resume s 1 (streamPrivate releaseSP scratch s.mem), req.ready.pool.selectSend,
    req.data.2, writable (by decide) (by decide), 1, req.put, ?_⟩
  obtain ⟨sp, thread⟩ := req.caller
  unfold sendReply
  exact ite_eq_left ⟨req.pc, req.ret, sp, thread,
    by rw [sp, thread, req.ready.guard]; decide, req.data.1⟩

/-- Any admitted response enqueues the buffer, returns one and
continues at the actual link with only the private stack replaced. -/
theorem Sent.result (sent : Sent scratch s t) :
    t = resume s 1 (streamPrivate releaseSP scratch s.mem) := by
  obtain ⟨_, _, _, ok, pool, reply⟩ := sent
  rw [pool.stored.2.2.1] at reply
  unfold sendReply at reply
  split at reply
  · exact (Option.some.inj reply).symm
  contradiction

/-- The response alters no caller, heap or code bytes. -/
theorem Sent.frame (sent : Sent scratch s t) :
    Framed s.mem t.mem 0x7000 (releaseSP.toNat - 0x7000) := by
  rw [sent.result]
  dsimp only [resume]
  exact streamPrivate_frame releaseSP scratch s.mem

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
