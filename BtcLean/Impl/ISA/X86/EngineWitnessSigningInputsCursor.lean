import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsLocal

/-!
  # The current x86-64 input comparison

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
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The body keeps its frame, the first effective input slot and the
effective count while the cursor advances through the table. -/
def LoopInputs (m : Memory) (count : Nat) : Prop :=
  readLE m (bodySP + 104) 8 = readLE m (signingSP + 72 + 8) 8 ∧
  readLE m (bodySP + 88) 8 = word count

/-- The live input comparison in the body encoder. -/
structure InputCursor (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (s : State) : Prop where
  /-- The signing data remains intact. -/
  ctx : WireBody tx i hash sig method ptr q s.mem
  /-- Only the first n inputs have reached the hash. -/
  ready : WireWriter s.mem (SerializerInputs.bytes ctx.effective n)
  /-- Both words are saved above the index spill. -/
  saved : LoopInputs s.mem ctx.effective.inputs.val.length
  /-- The cursor never passes the end of the measured vector. -/
  bound : n ≤ ctx.effective.inputs.val.length
  /-- The next instruction compares the cursor with the count. -/
  pc : s.pc = btcdAMD64TxEncodeBodyBase + 404
  /-- The original stack and thread survive. -/
  caller : s.regs 4 = bodySP ∧ s.regs 5 = bodySP + 112 ∧ s.regs 14 = 0x6000 ∧
    s.fsBase = q.fsBase ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- Both the slice and transaction refer to the live header. -/
  slice : s.regs 2 = signingSP + 72 ∧ s.regs 11 = readLE s.mem (signingSP + 72 + 8) 8 ∧
    s.regs 12 = word ctx.effective.inputs.val.length
  /-- The index register names the next input to encode. -/
  index : s.regs 0 = word n

private theorem inputLt {k : Nat} (h : n ≤ k) (small : k ≤ 2 ^ 15) :
    (word n).toInt < (word k).toInt ↔ n < k := by
  simp only [word, BitVec.toInt, BitVec.toNat_ofNat]
  omega

/-- Both operands are in signed range, so the reached comparison
saves the next index exactly when an input remains. -/
theorem InputCursor.test (cur : InputCursor tx i hash sig method ptr q n s) :
    ∃ t, CheckedTrace cur.ctx.space.outputs.grant s t ∧
      t.pc = btcdAMD64TxEncodeBodyBase + (if n < cur.ctx.effective.inputs.val.length
        then 409 else 483) ∧ t.regs = s.regs ∧ t.fsBase = s.fsBase ∧ t.mem = s.mem := by
  have img := SigningSerial.bodyEncoder cur.ready.linked
  obtain ⟨_, t, trace, pc, same⟩ :=
    serializerInputsTest (p := cur.ctx.space.outputs.grant) (r := s.regs)
       (f := s.flags) (fs := s.fsBase) img.1 img.2.1
  rw [← cur.pc] at trace
  simp only [cur.index, cur.slice.2.2, inputLt cur.bound cur.ctx.bounded.2] at pc
  exact ⟨t, trace, pc, same⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
