import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferClosure

/-!
  # The measured RV64 closure call after the complete transaction

  Checked claims:
  * The two original nil words and full body stream survive the checked call to the release.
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

/-- The deferred function receives the measured closure while both
earlier links, the complete digest state and saved nil pair remain live. -/
structure ReleaseEntry (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (s : State) : Prop where
  /-- Both original links, the flag and body result survive. -/
  slots : DeferSlots method s.mem
  /-- The original digest and linked helpers survive. -/
  ready : WireWriter s.mem prior
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem s.mem
  /-- Control enters the linked release method. -/
  pc : s.pc = btcdRV64TxEncodeDeferBase
  /-- The call links to the measured continuation. -/
  link : s.regs 1 = btcdRV64TxEncodeBase + 220
  /-- The stack and thread are unchanged. -/
  caller : s.regs 2 = serializerSP ∧ s.regs 27 = 0x6000
  /-- The actual closure register names the recorded channel and slice. -/
  closure : s.regs 26 = serializerSP + 88 ∧ ReleaseData s.mem (s.regs 26)

/-- The original body return invokes its own deferred closure with
the actual allocation and the same completed transaction stream. -/
theorem BodyReturned.release (done : BodyReturned baseMem tx i h sig method ptr v) :
    ∃ s, CheckedTrace permissions v s ∧
      ReleaseEntry baseMem method (Codec.encode done.ctx.effective) s := by
  have code := SigningSerial.encode done.ready.linked
  obtain ⟨_, fn, _, _, _, _, _, _, _, slot⟩ := done.ctx.active
  obtain ⟨s, path, pc, ret, sp, gor, addr, mem⟩ :=
    wireDeferCall code.1 code.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (readable (by decide)) (by decide) done.caller.1 slot fn
  rw [← done.pc] at path
  rw [done.result.1, done.result.2] at mem
  refine ⟨s, path, mem.symm ▸ done.ctx.slots.disarm, ?_, ?_, pc, ret,
    ⟨sp, gor.trans done.caller.2⟩, addr, ?_⟩
  · rw [mem]
    exact done.ready.caller (deferSaved_frame _ _ _ _) (by decide) (by decide)
  · rw [mem]
    exact done.ctx.support.stack (deferSaved_frame _ _ _ _) (by decide) (by decide)
  rw [addr, mem]
  exact done.ctx.active.release

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
