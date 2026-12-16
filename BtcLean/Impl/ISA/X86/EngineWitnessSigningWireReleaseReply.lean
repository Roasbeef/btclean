import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferRequest

/-!
  # The x86-64 private channel response

  Checked claims:
  * Each reached send admits a response under arbitrary private scratch.
  * The service uses the original submitted element and the measured return slot.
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
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- The four copy grants preserve the earlier service method's
mapped code and every byte of its executable interval. -/
theorem wireLoaded {base : Word} {bytes : Array (BitVec 8)}
    (space : TxCopy.Buffers permissions body)
    (orig : Loaded live old m base bytes
      (UserSpan (hashAccess permissions).executable base bytes.size)) :
    Loaded live old m base bytes
      (UserSpan (hashAccess space.outputs.grant).executable base bytes.size) := by
  obtain ⟨mapped, ex, span⟩ := orig
  refine ⟨mapped, ex.mono ?_, span⟩
  intro a seen
  exact ⟨seen.1, ((hashAfterCopies space).exactAccess.1 a).mpr
    ((hashOriginal.exactAccess.1 a).mp seen.2)⟩

/-- Only the guarded non-growing send may return through the reached
+55 link, with arbitrary private bytes strictly below the incoming SP. -/
def sendReply (scratch : Memory) (k : State) (ok : BitVec 8) : Option State :=
  if k.pc = btcdAMD64SelectSendBase ∧ k.regs 4 = releaseSP - 8 ∧
      readLE k.mem (k.regs 4) 8 = btcdAMD64TxEncodeDeferBase + 55 ∧
      k.regs 14 = 0x6000 ∧ (readLE k.mem (k.regs 14 + 16) 8).toNat < (k.regs 4).toNat ∧
      k.regs 3 = releaseSP + 16 then
    some (resume k (ok.zeroExtend 64) (clobber k.mem scratch (releaseSP - 8)))
  else none

/-- The external send consumes the submitted slice in the private pool
left empty by the earlier receive, using the reached method and arguments. -/
def Sent (p : Permissions) (scratch : Memory) (k t : State) : Prop :=
  Loaded live old k.mem btcdAMD64SelectSendBase btcdAMD64SelectSend
    (UserSpan p.executable btcdAMD64SelectSendBase btcdAMD64SelectSend.size) ∧
  UserSpan p.readable (k.regs 4) 8 ∧ UserSpan p.readable (k.regs 14 + 16) 8 ∧
  UserSpan p.readable (k.regs 3) 24 ∧
  UserSpan p.writable 0x7000 (shaScratch (releaseSP - 8)) ∧
  ∃ ok, SerializerChannel.Send k.mem btcdAMD64BinarySerializer
    (k.regs 3) (k.regs 0) none ok (some buffer) ∧ sendReply scratch k ok = some t

/-- Every private stack choice admits a response through the actual
link with the buffer from the measured closure. -/
theorem ReleaseRequest.answer (req : ReleaseRequest origin method prior k)
    (space : TxCopy.Buffers permissions body) (scratch : Memory) :
    ∃ t, Sent (hashAccess space.outputs.grant) scratch k t := by
  obtain ⟨top, _, thread, _⟩ := req.caller
  have prev := wirePrior space
  refine ⟨resume k 1 (clobber k.mem scratch (releaseSP - 8)),
    wireLoaded space req.data.pool.selectSend, ?_, ?_, ?_,
    wireWritable prev (by decide) (by decide), 1, req.put, ?_⟩
  · rw [top]; exact cloneRead prev (by decide)
  · rw [thread]; exact cloneRead prev (by decide)
  · rw [req.element]; exact cloneRead prev (by decide)
  unfold sendReply
  exact ite_eq_left ⟨req.pc, top, req.link, thread,
    by rw [top, thread, req.data.ready.guard]; decide, req.element⟩

/-- Every admitted send stores the measured buffer and returns success
through the actual link, changing only its private stack memory. -/
theorem Sent.result (sent : Sent p scratch k t) :
    t = resume k 1 (clobber k.mem scratch (releaseSP - 8)) := by
  obtain ⟨_, _, _, _, _, ok, pool, reply⟩ := sent
  rw [pool.stored.2.2.1] at reply
  unfold sendReply at reply
  split at reply
  · exact (Option.some.inj reply).symm
  contradiction

/-- The incoming link and every higher word survive the send. -/
theorem Sent.frame (sent : Sent p scratch k t) :
    Framed k.mem t.mem 0x7000 (shaScratch (releaseSP - 8)) := by
  rw [sent.result]
  dsimp only [resume]
  exact clobber_frame k.mem scratch (releaseSP - 8)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
