import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireIndex

/-!
  # The complete x86-64 outpoint in the running hash

  Checked claims:
  * The checked index writer returns through the earlier outpoint link.
  * Each SHA stack choice gives the entire current outpoint and both nil words.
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

/-- The index transmission starts after the previous hash and ends
at the checked return through the caller's preserved link. -/
def InputIndexUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (scratch : Memory) (v z : State) : Prop :=
  ∃ done : HashWritten tx i hash sig method ptr q n v, ∃ t,
    WireWordWritten done.held.ctx.space.outputs.grant false done.held.item.prevout.vout
      (SerializerInputs.bytes done.held.ctx.effective n ++ done.held.item.prevout.txid.val)
      scratch v t ∧ Returns (hashAccess done.held.ctx.space.outputs.grant) t (· = z)

/-- After the checked transaction ID write, the same input supplies
the index and the helper returns to +69 with the full outpoint. -/
theorem HashWritten.transmitIndex (done : HashWritten tx i hash sig method ptr q n v)
    (scratch : Memory) :
    ∃ z, InputIndexUpdate tx i hash sig method ptr q n scratch v z ∧
      InputPort tx i hash sig method ptr q n done.held.outpoint 69 z := by
  obtain ⟨t, sent⟩ := done.port.transmit done.held.indexRoom scratch
  have point := done.state.point.keep sent.frame (by decide)
  have input := done.state.input.keep sent.frame (by decide)
  have held := done.held.after sent.frame (by decide)
  obtain ⟨z, ret, pc, top, base, gor, seg, low, high, mem, result⟩ :=
    sent.exit done.held.ctx.space point.2.1 (by decide)
  exact ⟨z, ⟨done, t, sent, ret⟩, mem.symm ▸ held, mem.symm ▸ sent.ready,
    mem.symm ▸ input, pc, ⟨top, base.trans point.1, gor, seg.trans done.caller.2.2.2.1,
      low, high⟩, result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
