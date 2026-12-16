import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferEntry

/-!
  # The live RV64 closure after its guarded prologue

  Checked claims:
  * The measured closure survives both link stores and the 48-byte adjustment.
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

/-- The linked deferred release reserves exactly 48 bytes. -/
def releaseSP : Word := serializerSP - 48

/-- The release frame contains the actual encoder return link and the
incoming closure still supplies the full eight-byte buffer. -/
structure ReleaseStack (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (s : State) : Prop where
  /-- The encoder and both earlier return links are intact. -/
  slots : DeferSlots method s.mem
  /-- The complete body stream remains available to the signing caller. -/
  ready : WireWriter s.mem prior
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem s.mem
  /-- The release reached the first closure load. -/
  pc : s.pc = btcdRV64TxEncodeDeferBase + 24
  /-- The actual adjusted stack and thread are live. -/
  caller : s.regs 2 = releaseSP ∧ s.regs 27 = 0x6000
  /-- The indirect call's link is stored at the new frame base. -/
  link : readLE s.mem releaseSP 8 = btcdRV64TxEncodeBase + 220
  /-- The linked closure and all four captured fields are intact. -/
  closure : s.regs 26 = serializerSP + 88 ∧ ReleaseData s.mem (s.regs 26)

/-- The live stack guard selects the non-growing prologue and
both actual stores save the same incoming release link. -/
theorem ReleaseEntry.enter (call : ReleaseEntry baseMem method prior s) :
    ∃ t, CheckedTrace permissions s t ∧ ReleaseStack baseMem method prior t := by
  have code := SigningSerial.release call.ready.linked
  obtain ⟨top, gor⟩ := call.caller
  obtain ⟨t, step, pc, sp, g, ptr, mem⟩ :=
    wireDeferStart (sp := releaseSP) code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [gor]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [gor, top, call.ready.guard]; decide)
  rw [← call.pc] at step
  rw [show releaseSP + 0 = releaseSP by decide, call.link] at mem
  have frame : Framed s.mem t.mem releaseSP 8 := by
    rw [mem]; exact fun _ _ gap => gap.read_store _ _
  refine ⟨t, step, call.slots.keep frame (by decide), call.ready.stack frame (by decide)
    (by decide), call.support.stack frame (by decide) (by decide), pc, ⟨sp, g.trans gor⟩,
    ?_, ptr.trans call.closure.1, ?_⟩
  · rw [mem, readLE_store64]
  have data := call.closure.2
  rw [call.closure.1] at data
  rw [ptr, call.closure.1]
  unfold ReleaseData at data ⊢
  obtain ⟨channel, buf, len, cap⟩ := data
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))]
  exacts [channel, buf, len, cap]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
