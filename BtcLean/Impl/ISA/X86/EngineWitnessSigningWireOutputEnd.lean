import BtcLean.Impl.ISA.X86.EngineWitnessSigningOutputsResume

/-!
  # The exhausted x86-64 output loop

  Checked claims:
  * The equality case reaches the witness test without dereferencing a terminal slot.
  * The SHA stream holds every non-witness transaction field before lock time.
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

/-- The serializer is poised to check the no-witness flag after all
effective outputs have been sent, possibly none. -/
structure OutputsComplete (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q u : State) : Prop where
  /-- The effective transaction and original entry remain available. -/
  ctx : WireBody tx i hash sig method ptr q u.mem
  /-- SHA contains all fields preceding lock time. -/
  ready : WireWriter u.mem (SerializerOutputs.bytes ctx.effective ctx.effective.outputs.val.length)
  /-- The next instruction reads the witness flag. -/
  pc : u.pc = btcdAMD64TxEncodeBodyBase + 690
  /-- The original body caller, segment and zero vector survive. -/
  caller : u.regs 4 = bodySP ∧ u.regs 5 = bodySP + 112 ∧ u.regs 14 = 0x6000 ∧
    u.fsBase = q.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The transaction register points at the effective header. -/
  source : u.regs 2 = signingSP + 72
  /-- The cursor has reached the full output count. -/
  endIndex : u.regs 0 = word ctx.effective.outputs.val.length ∧ u.regs 0 = u.regs 12

/-- A cursor equal to the actual length takes the checked output exit.
All caller fields and the completed SHA prefix are retained. -/
theorem OutputCursor.exit (cur : OutputCursor tx i hash sig method ptr q n s)
    (done : n = cur.ctx.effective.outputs.val.length) :
    ∃ u, CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s u ∧
      OutputsComplete tx i hash sig method ptr q u := by
  obtain ⟨u, run, loc, regs, fs, mem⟩ := cur.test
  rw [ite_eq_right (Nat.not_lt.mpr done.ge)] at loc
  have ctx : WireBody tx i hash sig method ptr q u.mem := mem.symm ▸ cur.ctx
  refine ⟨u, hashAccess_trace run, ctx, ?_, loc, ?_, ?_, ?_⟩
  · change WireWriter u.mem
      (SerializerOutputs.bytes cur.ctx.effective cur.ctx.effective.outputs.val.length)
    rw [mem, ← done]
    exact cur.ready
  · rw [regs, fs]
    exact cur.caller
  · rw [regs]
    exact cur.slice.1
  rw [regs, cur.index, cur.slice.2.2]
  exact ⟨congrArg word done, congrArg word done⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
