import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactReturn

/-!
  # An RV64 count transmission and its checked return

  Checked claims:
  * A single service reply separates two checked instruction traces.
  * The measured bytes are appended to the incoming receiver in both width cases.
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

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- The complete bounded count update has one concrete, framed SHA
reply. Its two instruction traces include the call and final return. -/
structure CompactUpdate (scratch : Memory) (prior : List UInt8) (sp link : Word)
    (n : Nat) (s v : State) : Prop where
  /-- The count call starts at its actual linked method. -/
  entry : CompactEntry sp link n s
  /-- One actual call and one particular writer result supply this exit. -/
  path : ∃ t u, CompactSend sp link n s t ∧
    ShaWriteRequest (compactLink (word n)) prior (CompactSize.encode (UInt64.ofNat n)) t ∧
    ShaWriteGrant scratch (compactLink (word n)) prior (CompactSize.encode (UInt64.ofNat n)) t u ∧
    CompactExit sp link u v
  /-- Both incoming links survive the SHA update. -/
  links : CompactLinks sp link s.mem v.mem
  /-- The sender's stream has the independently encoded count appended. -/
  writer : WireWriter v.mem (prior ++ CompactSize.encode (UInt64.ofNat n))

/-- Every independent stack choice admits the same count update on
the live writer, with an exact checked call and return. -/
theorem CompactEntry.transmit (entry : CompactEntry sp link n s)
    (ready : WireWriter s.mem prior) (fits : prior.length + 3 < 2 ^ 64) (scratch : Memory) :
    ∃ v, CompactUpdate scratch prior sp link n s v := by
  obtain ⟨t, sent, held⟩ := entry.send ready
  have ask := sent.request entry held fits
  obtain ⟨u, reply⟩ := ask.grant scratch
  obtain ⟨v, back, live, links⟩ := sent.finish entry held reply
  exact ⟨v, entry, ⟨t, u, sent, ask, reply, back⟩, links, live⟩

/-- The linked count writer returns to its caller with a nil error. -/
theorem CompactUpdate.returned (run : CompactUpdate scratch prior sp link n s v) :
    v.pc = link ∧ v.regs 2 = sp + 40 ∧ v.regs 27 = 0x6000 ∧
      v.regs 10 = 0 ∧ v.regs 11 = 0 := by
  obtain ⟨_, _, _, _, _, exit⟩ := run.path
  exact ⟨exit.pc, exit.caller.1, exit.caller.2, exit.result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
