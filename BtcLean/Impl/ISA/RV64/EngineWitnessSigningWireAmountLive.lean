import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountSlots

/-!
  # The retained RV64 output writer state

  Checked claims:
  * The live amount and its script belong to the same edited record.
  * The caller slots and writer survive stores confined to the eight-byte buffer.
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

/-- The effective output at the serializer's active cursor. -/
def OutputHeld.item (held : OutputHeld baseMem tx i h sig method ptr n m) : TxOut :=
  held.ctx.effective.outputs.val[n]'held.active

/-- All relevant state between the amount and the script calls. -/
structure OutputLive (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8) (ptr : Word)
    (n : Nat) (prior : List UInt8) (m : Memory) : Prop where
  /-- The transaction and cursor still identify this output. -/
  held : OutputHeld baseMem tx i h sig method ptr n m
  /-- The receiver contains exactly the submitted bytes. -/
  ready : WireWriter m prior
  /-- The serializer can reload the effective row after the call. -/
  slots : OutputSlots m (TxCopy.outputRow n)

/-- The scratch area is distinct from the saved words and both arrays. -/
theorem OutputLive.buffered (live : OutputLive baseMem tx i h sig method ptr n prior m)
    (frame : Framed m heap buffer 8) : OutputLive baseMem tx i h sig method ptr n prior heap := by
  refine ⟨live.held.buffered frame, live.ready.buffered frame, ?_⟩
  unfold OutputSlots
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact live.slots

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
