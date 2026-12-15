import BtcLean.Impl.ISA.X86.EngineWitnessCloneCursor
import BtcLean.Impl.ISA.Spend.TxCopyPrefix

/-!
  # A checked prefix of the x86-64 input array

  Checked claims:
  * The first loop test has the allocated array, index zero and both
    measured counts. All completed entries have their original bytes.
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

variable {space : TxCopy.Buffers permissions body}

/-- The active registers, caller, local header and published prefix
correspond to one ordered transaction copy. -/
structure CloneInput (body : TxBody) (i : Nat) (a b : State) (n : Nat) (z : State) : Prop where
  /-- The next instruction tests the input cursor. -/
  pc : z.pc = btcdAMD64ShallowCopyTxBase + 320
  /-- The original caller and reserved registers remain available. -/
  caller : z.regs 4 = cloneSP + 8 ∧ z.regs 5 = cloneSP + 232 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = a.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- The two source registers retain the original transaction and table. -/
  origin : z.regs 2 = window 0 + 8 ∧ z.regs 6 = 0x1000000
  /-- Source and destination bounds are the same actual count. -/
  counts : z.regs 7 = word body.inputs.val.length ∧ z.regs 8 = word body.inputs.val.length
  /-- CX tracks the number of records already published. -/
  cursor : z.regs 1 = word n
  /-- The destination is the input array. -/
  dest : z.regs 0 = TxCopy.inputRows
  /-- This is a valid test, including the final one. -/
  bound : n ≤ body.inputs.val.length
  /-- Each published pointer reaches a copy of the corresponding original record. -/
  done : TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96 n z.mem
  /-- All eight header fields have their measured contents. -/
  fields : CloneLocal body z.mem
  /-- BP, the caller, the transaction pointer and the original objects remain live. -/
  kept : CloneFrame b.mem z.mem

/-- Input copying starts with all three allocations and no published pointer. -/
theorem CloneCursor.beginInputs (start : CloneRequest body a b)
    (launch : CloneLaunch body space first second third b c d e f g)
    (cursor : CloneCursor body g z) :
    CloneInput body i a b 0 z := by
  obtain ⟨sp, bp, gor, tls, lo, hi⟩ := cursor.caller
  have seg : z.fsBase = a.fsBase := by
    rw [tls, launch.inputs.returns.2.2.2.2.1, launch.rows.tls,
      launch.pair.outputs.returns.2.2.2.2.1, launch.pair.tables.tls,
      launch.pair.inputs.returns.2.2.2.2.1, start.caller.2.2.2.1]
  refine ⟨cursor.pc, ⟨sp, bp, gor, seg, lo, hi⟩, cursor.origin, cursor.counts, cursor.cursor,
    cursor.dest, Nat.zero_le _, TxCopy.Prefix.empty, ?_, launch.kept.trans cursor.frame⟩
  rw [cursor.mem]
  iterate 3 apply CloneLocal.save _ (by decide) (by decide)
  exact launch.localFields.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
