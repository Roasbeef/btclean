import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireReleaseBack

/-!
  # The RV64 encoder returns to its caller

  Checked claims:
  * The actual encoder RET carries the two nil words to the original hash callback.
  * Both processor-level returns preserve the measured signing body.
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

/-- The callback regains control with the transaction body
encoded and the method word waiting in its original slot. -/
structure EncoderReturned (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (s : State) : Prop where
  /-- The original driver link, writer and signing method are still in place. -/
  slots : SerializerSlots method s.mem
  /-- The receiver holds the entire serialized body. -/
  ready : WireWriter s.mem prior
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem s.mem
  /-- The original callback reached its post-encoding error test. -/
  pc : s.pc = btcdRV64CalcSignatureHashFuncBase + 60
  /-- The callback stack and thread have been restored. -/
  caller : s.regs 2 = encoderSP ∧ s.regs 27 = 0x6000
  /-- The two saved body error words reach the exact return registers. -/
  result : s.regs 10 = 0 ∧ s.regs 11 = 0

/-- The serializer reloads its original incoming link and two saved
nil error words before returning to the hash callback. -/
theorem Released.finish (state : Released baseMem method prior s) :
    ∃ t, CheckedTrace permissions s t ∧ EncoderReturned baseMem method prior t := by
  have code := SigningSerial.encode state.ready.linked
  obtain ⟨slots, _, ok, err⟩ := state.slots
  obtain ⟨t, run, pc, sp, gor, nil, obj, mem⟩ :=
    wireDeferReturn (btcdRV64CalcSignatureHashFuncBase + 60) code.1 code.2.1
      (readable (by decide)) (by decide) state.caller.1 slots.link (by decide)
  rw [← state.pc] at run
  exact ⟨t, run, mem.symm ▸ slots, mem.symm ▸ state.ready, mem.symm ▸ state.support,
    pc, ⟨sp, gor.trans state.caller.2⟩,
    nil.trans ok, obj.trans err⟩

/-- The release response uses independent lower stack contents before
the two linked returns to the callback. -/
theorem ReleaseRequest.finish (req : ReleaseRequest baseMem method prior s) (scratch : Memory) :
    ∃ t u, Sent scratch s t ∧ CheckedTrace permissions t u
      ∧ EncoderReturned baseMem method prior u := by
  obtain ⟨t, sent⟩ := req.answer scratch
  obtain ⟨v, back, done⟩ := req.back sent
  obtain ⟨u, ret, result⟩ := done.finish
  exact ⟨t, u, sent, back.trans ret, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
