import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireRecord

/-!
  # The exhausted x86-64 input vector

  Checked claims:
  * The final signed comparison reaches the output-count path with the full counted input stream.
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

/-- The serializer has passed the last active input and retains its
transaction, caller and stream for the output count. -/
structure InputsComplete (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q u : State) : Prop where
  /-- The effective transaction and its copied arrays are still live. -/
  ctx : WireBody tx i hash sig method ptr q u.mem
  /-- The writer contains the version and every counted input in order. -/
  ready : WireWriter u.mem (Codec.encode tx.body.version ++ Codec.encode ctx.effective.inputs)
  /-- The next block prepares the output count. -/
  pc : u.pc = btcdAMD64TxEncodeBodyBase + 483
  /-- The body caller retains its stack and zero register. -/
  caller : u.regs 4 = bodySP ∧ u.regs 5 = bodySP + 112 ∧ u.regs 14 = 0x6000 ∧
    u.fsBase = q.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The transaction pointer names the selected working body. -/
  source : u.regs 2 = signingSP + 72
  /-- The compared registers agree on the final input count. -/
  endIndex : u.regs 0 = word ctx.effective.inputs.val.length ∧ u.regs 0 = u.regs 12

/-- Equality at the final input comparison skips the slot read and
leaves the independent encoding of the full counted vector. -/
theorem InputCursor.exit
    (cur : InputCursor tx i hash sig method ptr q (inputCount tx.body method) s) :
    ∃ u, CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s u ∧
      InputsComplete tx i hash sig method ptr q u := by
  obtain ⟨u, run, loc, regs, fs, mem, ready⟩ := cur.finish cur.ctx.length.symm
  have ctx : WireBody tx i hash sig method ptr q u.mem := mem.symm ▸ cur.ctx
  refine ⟨u, run, ctx, ready, loc, ?_, ?_, ?_⟩
  · rw [regs, fs]
    exact cur.caller
  · rw [regs]
    exact cur.slice.1
  rw [regs, cur.index, cur.slice.2.2, cur.ctx.length, ctx.length]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
