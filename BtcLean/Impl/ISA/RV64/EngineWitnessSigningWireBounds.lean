import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSlice

/-!
  # Bounded input script updates

  Checked claims:
  * The exact prefix, script and sequence fit in the running byte count.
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

/-- The script count is computed from the effective row length. -/
def InputHeld.counted (held : InputHeld baseMem tx i h sig method ptr n m) : List UInt8 :=
  held.outpoint ++ CompactSize.encode (UInt64.ofNat held.item.scriptSig.code.val.length)

/-- At every cursor, the actual stream has room for both the complete
script payload and the final four-byte sequence word. -/
theorem InputHeld.scriptRoom (held : InputHeld baseMem tx i h sig method ptr n m) :
    held.counted.length + held.item.scriptSig.code.val.length + 4 < 2 ^ 64 := by
  have len : (Codec.encode held.item.prevout.vout).length = 4 := encodeBitVecLE_length _ _
  have bound := held.scriptBound
  have count := compactArgument_length (lt_of_le_of_lt bound (by decide))
  have := held.room
  simp only [InputHeld.counted, InputHeld.outpoint, List.length_append, len,
    held.item.prevout.txid.property]
  omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
