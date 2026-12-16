import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamFrame

/-!
  # The scoped RV64 SHA write result

  Checked claims:
  * Every permitted caller gets a full count, nil error and the correct stream.
  * Private stack choices stay independent of the incoming message and slice.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)

open BtcLean.Serialize

variable {link : Word} {prior payload : List UInt8}

/-- Every call admits a representative primitive response with the
declared frame, actual link and correct running state. -/
structure ShaWriteGrant (scratch : Memory) (link : Word) (prior payload : List UInt8)
    (s t : State) : Prop where
  /-- The reply uses the same arguments, memory and private stack. -/
  reply : streamReply link scratch s = some t
  /-- Control returns to the caller's next instruction. -/
  pc : t.pc = link
  /-- The stack pointer and thread are unchanged. -/
  caller : t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27
  /-- The writer reports the full byte count and a nil error. -/
  result : t.regs 10 = s.regs 12 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0
  /-- Unaffected reads retain the original values. -/
  frame : StreamFrame s.mem t.mem (s.regs 2) (s.regs 10)
  /-- The actual source is still present after the call. -/
  source : ShaReply.argument t.mem (s.regs 11) (s.regs 12) = payload
  /-- The receiver now represents the entire concatenation. -/
  stream : ShaStream.At t.mem (s.regs 10) (prior ++ payload)

/-- Every private stack choice permits this request to return the
updated receiver while retaining the original source bytes. -/
theorem ShaWriteRequest.grant
    {accesses : Permissions} (req : ShaWriteRequest link prior payload s accesses)
    (scratch : Memory) :
    ∃ t, ShaWriteGrant scratch link prior payload s t := by
  have frame := streamMemory_frame scratch s
  have mem : (streamResult scratch s).mem = streamMemory scratch s := by
    dsimp only [streamResult]
  refine ⟨streamResult scratch s, req.accept scratch, req.returnPC, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  all_goals rw [mem]
  exacts [frame, req.source frame, req.update scratch]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
