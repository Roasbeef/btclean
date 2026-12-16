import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferStack

/-!
  # The measured RV64 buffer release request

  Checked claims:
  * The live writer stack supplies the actual 8/8 element and its original nonzero channel.
  * The checked jump reaches the loaded nonblocking send with return link +52.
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

open BtcLean.Impl.ISA.SerializerChannel (channel)

/-- The three copied words and channel register supply exactly the
shared successful-send relation for the empty private channel. -/
theorem ReleaseData.put (held : ReleaseData m ptr)
    (slot : readLE (sendElement m releaseSP ptr) btcdRV64BinarySerializer 8 = channel) :
    SerializerChannel.Send (sendElement m releaseSP ptr) btcdRV64BinarySerializer
      (releaseSP + 24) (readLE m (ptr + 8) 8) none 1 (some buffer) := by
  obtain ⟨arg, buf, len, cap⟩ := held
  apply SerializerChannel.put slot arg
  all_goals
    simp (disch := decide) only [sendElement,
      show releaseSP + 24 + 8 = releaseSP + 32 by decide,
      show releaseSP + 24 + 16 = releaseSP + 40 by decide,
      DisjointRead.read_field, readLE_store64, buf, len, cap]

/-- The nonblocking send request reaches the linked runtime method
with the original channel and a freshly populated stack element. -/
structure ReleaseRequest (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (s : State) : Prop where
  /-- The two nil errors, method and caller links remain available. -/
  slots : DeferSlots method s.mem
  /-- The SHA and channel resources come from the loaded transaction. -/
  ready : WireWriter s.mem prior
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem s.mem
  /-- The linked nonblocking send is the actual target. -/
  pc : s.pc = btcdRV64SelectSendBase
  /-- The original release stack and thread survive. -/
  caller : s.regs 2 = releaseSP ∧ s.regs 27 = 0x6000
  /-- The call links to the measured +52 epilogue. -/
  ret : s.regs 1 = btcdRV64TxEncodeDeferBase + 52
  /-- The stack still holds the outer continuation. -/
  link : readLE s.mem releaseSP 8 = btcdRV64TxEncodeBase + 220
  /-- The element is the readable local triple at offset 24. -/
  data : s.regs 11 = releaseSP + 24 ∧ Span permissions.readable (s.regs 11) 24
  /-- The shared channel starts empty and can receive this exact buffer. -/
  put : SerializerChannel.Send s.mem btcdRV64BinarySerializer
    (s.regs 11) (s.regs 10) none 1 (some buffer)

/-- The release helper reads all closure fields and invokes the
actual trampoline with the copied stack triple and the same channel. -/
theorem ReleaseStack.request (state : ReleaseStack baseMem method prior s) :
    ∃ t, CheckedTrace permissions s t ∧ ReleaseRequest baseMem method prior t := by
  have code := SigningSerial.release state.ready.linked
  have jump := state.ready.pool.selectSendTrampoline
  obtain ⟨ptr, data⟩ := state.closure
  obtain ⟨t, path, pc, ret, sp, g, arg, elt, mem⟩ :=
    wireDeferSend code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) jump.1 jump.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (by rw [ptr]; exact readable (by decide)) (by rw [ptr]; decide) state.caller.1
  rw [← state.pc] at path
  have frame : Framed s.mem t.mem (releaseSP + 24) 24 :=
    mem.symm ▸ sendElement_frame _ _ _
  have ready := state.ready.stack frame (by decide) (by decide)
  refine ⟨t, path, state.slots.keep frame (by decide), ready,
    state.support.stack frame (by decide) (by decide), pc,
    ⟨sp, g.trans state.caller.2⟩, ret, ?_, ⟨elt, ?_⟩, ?_⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)), state.link]
  · rw [elt]; exact readable (by decide)
  rw [arg, elt, mem]
  exact data.put (mem ▸ ready.pool.channel)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
