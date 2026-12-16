import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordRet

/-!
  # The x86-64 measured previous output index

  Checked claims:
  * The active input supplies its own previous output index.
  * The transaction ID and index fit the streaming byte count.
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

/-- The independent prefix through the current outpoint includes
the full previous hash and the following little-endian output index. -/
def InputHeld.outpoint (held : InputHeld tx i hash sig method ptr q n m) : List UInt8 :=
  SerializerInputs.bytes held.ctx.effective n ++ held.item.prevout.txid.val ++
    Codec.encode held.item.prevout.vout

/-- The index is measured from offset 32 of the same row previously
used for the hash. The writer and buffer come from the outpoint frame. -/
theorem HashWritten.port (done : HashWritten tx i hash sig method ptr q n v) :
    WireWordPort tx.body false done.held.item.prevout.vout
      (SerializerInputs.bytes done.held.ctx.effective n ++ done.held.item.prevout.txid.val)
      (TxCopy.row (TxCopy.position i n method.toUInt32)) v := by
  obtain ⟨top, _, gor, _, low, high⟩ := done.caller
  exact ⟨done.held.ctx.space, done.state.ready, done.pc, ⟨top, gor, low, high⟩,
    done.result.2.1, done.state.point.2.2, done.held.row.1,
    (done.held.ctx.indexed done.held.active).fields.2.1⟩

/-- After the 32-byte hash there is still room for the index. -/
theorem InputHeld.indexRoom (held : InputHeld tx i hash sig method ptr q n m) :
    (SerializerInputs.bytes held.ctx.effective n ++ held.item.prevout.txid.val).length + 4 <
      2 ^ 64 := by
  rw [List.length_append, held.item.prevout.txid.property]
  have := held.room
  omega

/-- Input writer state on returning from the outpoint or script helper. -/
structure InputPort (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (site : Word) (z : State) : Prop where
  /-- The active record and both input cursor saves remain live. -/
  held : InputHeld tx i hash sig method ptr q n z.mem
  /-- The digest includes the entire helper payload. -/
  ready : WireWriter z.mem prior
  /-- The input writer's own saves and link are live. -/
  input : WireInputSlots z.mem (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The measured link is in the input writer. -/
  pc : z.pc = btcdAMD64WriteTxInBufBase + site
  /-- The stack, BP, thread, TLS and zero vector agree with the caller. -/
  caller : z.regs 4 = wireInputSP ∧ z.regs 5 = wireInputSP + 72 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = q.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- Both words of the error interface are nil. -/
  result : z.regs 0 = 0 ∧ z.regs 3 = 0

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
