import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireReleaseReply

/-!
  # The RV64 return from the deferred send

  Checked claims:
  * The private-stack response preserves the saved encoder link and both nil words.
  * The release returns to the actual +220 continuation with the complete stream.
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

/-- The release closure has returned to the serializer epilogue with
the complete stream and both nil error words available. -/
structure Released (baseMem : Memory) (method : UInt8) (prior : List UInt8) (s : State) : Prop where
  /-- The flag remains clear and both original nil words are available. -/
  slots : DeferSlots method s.mem
  /-- The same written stream and installed methods remain available. -/
  ready : WireWriter s.mem prior
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem s.mem
  /-- The indirect call returned through its actual link. -/
  pc : s.pc = btcdRV64TxEncodeBase + 220
  /-- The original serializer frame and thread have been restored. -/
  caller : s.regs 2 = serializerSP ∧ s.regs 27 = 0x6000

/-- The measured send and its admitted response preserve the earlier
closure link and supply the checked continuation in the encoder. -/
theorem ReleaseRequest.back (req : ReleaseRequest baseMem method prior s)
    (sent : Sent scratch s t) :
    ∃ u, CheckedTrace permissions t u ∧ Released baseMem method prior u := by
  have ready := req.ready.stack sent.frame (by decide) (by decide)
  have slots := req.slots.keep sent.frame (by decide)
  have code := SigningSerial.release ready.linked
  have here : t.pc = btcdRV64TxEncodeDeferBase + 52 := by rw [sent.result]; exact req.ret
  have caller : t.regs 2 = releaseSP ∧ t.regs 27 = 0x6000 := by
    rw [sent.result]
    exact req.caller
  obtain ⟨u, run, pc, stack, thread, mem⟩ :=
    wireDeferBack (r := t.regs) (btcdRV64TxEncodeBase + 220) code.1 code.2.1
      (by rw [caller.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [caller.1, sent.frame _ _ (separate (by decide) (by decide) (by decide)),
          req.link]) (by decide)
  rw [← here] at run
  rw [caller.1] at stack
  exact ⟨u, run, mem.symm ▸ slots, mem.symm ▸ ready,
    mem.symm ▸ req.support.stack sent.frame (by decide) (by decide), pc, stack,
      thread.trans caller.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
