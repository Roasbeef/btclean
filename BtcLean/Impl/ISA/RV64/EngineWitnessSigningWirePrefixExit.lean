import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePrefix

/-!
  # The script CompactSize on the RV64 input path

  Checked claims:
  * Each input has a checked call to the counted-byte and compact writers.
  * Every private stack choice reaches the payload branch.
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

/-- Both linked calls precede the actual measured CompactSize update. -/
def InputLengthUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (scratch : Memory) (w v : State) : Prop :=
  ∃ port : InputPort baseMem tx i h sig method ptr n prior 80 w,
    ∃ s u, CheckedTrace port.held.ctx.space.outputs.grant w s ∧
      ScriptInvocation baseMem tx i h sig method ptr n prior s ∧ CheckedTrace permissions s u ∧
      CompactUpdate scratch prior wireLengthSP (btcdRV64WriteVarBytesBufBase + 86)
        port.held.item.scriptSig.code.val.length u v

/-- The reached point after writing the script length and before
testing the nil result for the payload write. -/
structure CountedScript (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (v : State) : Prop where
  /-- The effective row remains available. -/
  held : InputHeld baseMem tx i h sig method ptr n v.mem
  /-- The SHA stream includes all prior fields and the measured length. -/
  live : VariableLive baseMem tx i h sig method ptr n
    (prior ++ CompactSize.encode (UInt64.ofNat held.item.scriptSig.code.val.length)) v.mem
  /-- The compact writer restored the original frame and thread. -/
  caller : v.regs 2 = wireVariableSP ∧ v.regs 27 = 0x6000
  /-- Both error words are nil at the actual continuation. -/
  returned : v.pc = btcdRV64WriteVarBytesBufBase + 86 ∧ v.regs 10 = 0 ∧ v.regs 11 = 0

/-- Every successful outpoint with room for the script count reaches
the actual script length return with the count added to the stream. -/
theorem InputPort.transmitLength (port : InputPort baseMem tx i h sig method ptr n prior 80 w)
    (room : prior.length + 3 < 2 ^ 64) (scratch : Memory) :
    ∃ v, InputLengthUpdate baseMem tx i h sig method ptr n prior scratch w v ∧
      CountedScript baseMem tx i h sig method ptr n prior v := by
  obtain ⟨s, call, inv⟩ := port.scriptCall
  obtain ⟨u, jump, live, entry⟩ := inv.prefixCall
  obtain ⟨v, run⟩ := entry.transmit live.ready room scratch
  obtain ⟨pc, stack, g, ok⟩ := run.returned
  have next := live.counted run
  exact ⟨v, ⟨port, s, u, call, inv, jump, run⟩, next.held, next, ⟨stack, g⟩, pc, ok⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
