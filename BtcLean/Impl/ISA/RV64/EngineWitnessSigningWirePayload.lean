import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePrefixExit

/-!
  # The RV64 call on the counted payload

  Checked claims:
  * Both successful zero and nonzero length prefixes reach the same writer.
  * All three script operands are reloaded from the counted-byte frame.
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

/-- A payload write uses the three saved operands after the prefix was sent. -/
structure PayloadCall (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (u : State) : Prop where
  /-- The script length has already reached the same receiver. -/
  live : VariableLive baseMem tx i h sig method ptr n prior u.mem
  /-- The method table supplies the SHA entry and return link. -/
  pc : u.pc = btcdRV64ShaWriteBase
  /-- The checked invocation links to the counted helper's epilogue. -/
  ret : u.regs 1 = btcdRV64WriteVarBytesBufBase + 116
  /-- The caller retains the counted-byte frame and the same goroutine. -/
  caller : u.regs 2 = wireVariableSP ∧ u.regs 27 = 0x6000
  /-- All four arguments are tied to the effective script and live receiver. -/
  args : u.regs 10 = hashPtr ∧ u.regs 11 = wireScriptAddress i n method ptr ∧
    u.regs 12 = word live.held.item.scriptSig.code.val.length ∧
    u.regs 13 = wireScriptCapacity i n method

/-- The successful length call reloads the measured payload and calls
the SHA method before examining any script bytes. -/
theorem CountedScript.send (state : CountedScript baseMem tx i h sig method ptr n prior v) :
    ∃ u, CheckedTrace permissions v u ∧
      PayloadCall baseMem tx i h sig method ptr n
        (prior ++ CompactSize.encode (UInt64.ofNat state.held.item.scriptSig.code.val.length))
        u := by
  have code := SigningSerial.variableMethod state.live.ready.linked
  obtain ⟨_, tab, obj, src, len, cap⟩ := state.live.slots
  obtain ⟨u, trace, loc, link, top, g, receiver, addr, size, room, mem⟩ :=
    variablePayload code.1 code.2.1 (readable (by decide)) (by decide)
      ⟨by decide, readable (by decide)⟩ state.live.ready.table state.caller.1 state.returned.2.1 tab
  rw [← state.returned.1] at trace
  have live : VariableLive baseMem tx i h sig method ptr n
      (prior ++ CompactSize.encode (UInt64.ofNat state.held.item.scriptSig.code.val.length))
      u.mem := by rw [mem]; exact state.live
  exact ⟨u, trace, live, loc, link, ⟨top, g.trans state.caller.2⟩,
    receiver.trans obj, addr.trans src, size.trans len, room.trans cap⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
