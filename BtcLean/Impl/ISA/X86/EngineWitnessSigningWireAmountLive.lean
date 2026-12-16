import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountSlots

/-!
  # Live x86-64 output fields

  Checked claims:
  * The retained cursor and output helper survive the measured scratch fill and the SHA frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- A frame below the saved output BP preserves the complete helper
context, including the earlier checked body link. -/
theorem WireOutputSlots.keep {row : Word} (saved : WireOutputSlots m row)
    (frame : WireFrame m heap n) (hi : n ≤ (wireOutputSP + 72).toNat) :
    WireOutputSlots heap row := by
  have keep {a : Word} {k : Nat} (lo : (wireOutputSP + 72).toNat ≤ a.toNat)
      (high : a.toNat + k ≤ hashPtr.toNat) := frame.upper (hi.trans lo) high
  unfold WireOutputSlots
  simp (disch := decide) only [keep]
  exact saved

/-- The effective output remains active while the writer consumes its fields. -/
structure OutputLive (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (m : Memory) : Prop where
  /-- The same output row and caller are retained. -/
  held : OutputHeld tx i hash sig method ptr q n m
  /-- The hash stream is the independently encoded prefix. -/
  ready : WireWriter m prior
  /-- Each reload uses the actual arguments and links. -/
  slots : WireOutputSlots m (TxCopy.outputRow n)

/-- Writing the eight-byte amount leaves the entire earlier stream
and both caller frames intact. -/
theorem OutputLive.buffered (live : OutputLive tx i hash sig method ptr q n prior m)
    (fill : Framed m heap buffer 8) :
    OutputLive tx i hash sig method ptr q n prior heap :=
  ⟨live.held.after (WireFrame.buffered fill _) le_rfl, live.ready.fill fill,
    live.slots.keep (WireFrame.buffered fill _) le_rfl⟩

/-- The output serializer can append its amount, a full length prefix
and even the maximum script without wrapping the SHA counter. -/
theorem OutputHeld.room (held : OutputHeld tx i hash sig method ptr q n m) :
    (SerializerOutputs.bytes held.ctx.effective n).length + (17 + 2 ^ 20) < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (SerializerOutputs.bound (i := i)
    (sig := sig) (method := method.toUInt32) held.ctx.space.bounds held.ctx.size n)
      (17 + 2 ^ 20)) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
