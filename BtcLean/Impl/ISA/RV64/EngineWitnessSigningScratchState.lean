import BtcLean.Impl.ISA.RV64.EngineWitnessSigningScratchFrame

/-!
  # The empty-channel allocation rejoins the RV64 encoder

  Checked claims:
  * The selected encoder resumes at the actual +124 link.
  * All eight new bytes are zero and the defer flag is still clear.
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

/-- The reached encoder can now construct its live slice and its
deferred return to the pool. No data has been serialized yet. -/
structure ScratchAt (method : UInt8) (k b : State) : Prop where
  /-- The return uses the actual allocation link. -/
  pc : b.pc = btcdRV64TxEncodeBase + 124
  /-- The runtime preserves the encoder stack pointer and goroutine. -/
  caller : b.regs 2 = serializerSP ∧ b.regs 27 = 0x6000
  /-- The result register points at the chosen eight bytes. -/
  ptr : b.regs 10 = buffer
  /-- The eight returned bytes start zero. -/
  clear : ∀ j, j < 8 → b.mem (b.regs 10 + word j) = 0
  /-- The response respects both caller boundaries. -/
  frame : ScratchFrame k.mem b.mem
  /-- The linked arguments and signing method survive. -/
  slots : SerializerSlots method b.mem
  /-- The original code remains installed. -/
  linked : SigningSerial b.mem
  /-- The same channel and helpers remain installed. -/
  images : PoolImages b.mem
  /-- The guard remains readable. -/
  guard : readLE b.mem (0x6000 + 16) 8 = 0x7000
  /-- No deferred action has run or been armed. -/
  bit : readLE b.mem (serializerSP + 71) 1 = 0

/-- The two independent runtime responses give the live encoder
continuation through the linked call and its actual return word. -/
theorem ScratchGrant.state {second : Memory} (ask : ReceiveAt method g k)
    (answer : Received scratch k e) (call : ScratchCall e a)
    (grant : ScratchGrant second a b) : ScratchAt method k b := by
  have frame := grant.frame answer call
  exact ⟨grant.caller.1.trans call.link, ⟨grant.caller.2.1.trans call.caller.1,
    grant.caller.2.2.1.trans call.caller.2⟩, grant.ptr,
    by rw [grant.ptr]; exact grant.clear,
    frame, frame.slots ask.slots, SigningSerial.after ask.linked frame.kept,
    ask.images.after frame.kept,
    by rw [grant.kept _ _ (low (by decide))
      (separate (by decide) (by decide) (by decide)), call.guard],
    by rw [frame.read (by decide) (by decide), ask.call.locals.1]⟩

/-- A failed channel call followed by a fresh byte allocation is
available for all choices of the two private stack snapshots. -/
theorem ReceiveAt.allocate (ask : ReceiveAt method g k) (first : Memory) :
    ∃ e a, Received first k e ∧ ScratchCall e a ∧
      ∀ second, ∃ b, ScratchGrant second a b ∧ ScratchAt method k b := by
  obtain ⟨e, answer⟩ := ask.answer first
  obtain ⟨a, call⟩ := answer.request ask
  refine ⟨e, a, answer, call, ?_⟩
  intro second
  obtain ⟨b, grant⟩ := call.grant second
  exact ⟨b, grant, grant.state ask answer call⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
