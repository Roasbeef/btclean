import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputSent
import BtcLean.Impl.ISA.X86.ExecuteSerializerOutputsCall

/-!
  # The current x86-64 output comparison

  Checked claims:
  * The loop keeps its actual working slice and prior hash stream.
  * A checked signed test chooses the active or exhausted branch.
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
  {output : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The body keeps its frame, the first effective output slot and the
effective count while the cursor advances through the table. -/
def LoopOutputs (m : Memory) (count : Nat) : Prop :=
  readLE m (bodySP + 96) 8 = readLE m (signingSP + 72 + 32) 8 ∧
  readLE m (bodySP + 88) 8 = word count

/-- The live output comparison in the body encoder. -/
structure OutputCursor (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (s : State) : Prop where
  /-- The signing data remains intact. -/
  ctx : WireBody tx i hash sig method ptr q s.mem
  /-- The method and index follow the ordinary signing path. -/
  regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)
  /-- Only the first n outputs have reached the hash. -/
  ready : WireWriter s.mem (SerializerOutputs.bytes ctx.effective n)
  /-- Both words are saved above the index spill. -/
  saved : LoopOutputs s.mem ctx.effective.outputs.val.length
  /-- The cursor never passes the end of the measured vector. -/
  bound : n ≤ ctx.effective.outputs.val.length
  /-- The next instruction compares the cursor with the count. -/
  pc : s.pc = btcdAMD64TxEncodeBodyBase + 611
  /-- The original stack and thread survive. -/
  caller : s.regs 4 = bodySP ∧ s.regs 5 = bodySP + 112 ∧ s.regs 14 = 0x6000 ∧
    s.fsBase = q.fsBase ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- Both the slice and transaction refer to the live header. -/
  slice : s.regs 2 = signingSP + 72 ∧ s.regs 11 = readLE s.mem (signingSP + 72 + 32) 8 ∧
    s.regs 12 = word ctx.effective.outputs.val.length
  /-- The index register names the next output to encode. -/
  index : s.regs 0 = word n

private theorem outputLt {k : Nat} (h : n ≤ k) (small : k ≤ 2 ^ 17) :
    (word n).toInt < (word k).toInt ↔ n < k := by
  simp only [word, BitVec.toInt, BitVec.toNat_ofNat]
  omega

/-- Both operands are in signed range, so the reached comparison
saves the next index exactly when an output remains. -/
theorem OutputCursor.test (cur : OutputCursor tx i hash sig method ptr q n s) :
    ∃ t, CheckedTrace cur.ctx.space.outputs.grant s t ∧
      t.pc = btcdAMD64TxEncodeBodyBase + (if n < cur.ctx.effective.outputs.val.length
        then 616 else 690) ∧ t.regs = s.regs ∧ t.fsBase = s.fsBase ∧ t.mem = s.mem := by
  have img := SigningSerial.bodyEncoder cur.ready.linked
  obtain ⟨_, t, trace, pc, same⟩ :=
    serializerOutputsTest (p := cur.ctx.space.outputs.grant) (r := s.regs)
       (f := s.flags) (fs := s.fsBase) img.1 img.2.1
  rw [← cur.pc] at trace
  simp only [cur.index, cur.slice.2.2,
    outputLt cur.bound (cur.ctx.outputLength cur.regular).2] at pc
  exact ⟨t, trace, pc, same⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
