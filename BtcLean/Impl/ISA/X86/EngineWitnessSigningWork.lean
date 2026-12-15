import BtcLean.Impl.ISA.X86.EngineWitnessSigningProgress
import BtcLean.Impl.ISA.X86.ExecuteSigningLimit
import BtcLean.Impl.ISA.Spend.TxCopyOutputSigning

/-!
  # The output header through signing-mode edits

  Checked claims:
  * A count change fits the working area and preserves every other
    header field. The two shortened modes are disjoint.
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

open BtcLean.Script.Sighash

variable {len seq blank : Nat} {value : Word} {w : State}

/-- The working transaction just before input-slice selection.
The two counters record progress through the mode-specific edits. -/
structure SigningWork (body : TxBody) (i : Nat) (method : UInt8)
    (ptr : Word) (len : Nat) (z : State) (seq blank : Nat) (w : State) : Prop where
  /-- The transaction and arguments remain in the signing frame. -/
  caller : w.regs 4 = signingSP + 8 ∧ w.regs 5 = signingSP + 240 ∧ w.regs 14 = 0x6000 ∧
    w.fsBase = z.fsBase ∧ w.regs 46 = 0 ∧ w.regs 47 = 0
  /-- The index is still the one chosen by the engine. -/
  selected : w.regs 10 = word i
  /-- Only the count of outputs depends on the signing mode. -/
  fields : SigningBody body w.mem (signingSP + 72) TxCopy.inputTable
    (word body.inputs.val.length) (word body.inputs.val.length)
    (word (TxCopy.outputCount i body.outputs.val.length method.toUInt32))
  /-- Both arrays have their measured contents after these edits. -/
  data : SigningData body i ptr len body.inputs.val.length seq blank w.mem
  /-- The original caller and transaction still supply the other reads. -/
  frame : SigningFrame z.mem w.mem

/-- The count write at signing SP plus 112 touches only the working header. -/
theorem signingLimit_frame {m : Memory} {value : Word} :
    SigningFrame m (storeLE 8 m (signingSP + 112) value) := by
  intro x n _ gap _
  exact (gap.storeField 40 8 (by decide)).read_store ..

/-- Replacing the output length retains all other fields, including
the original output pointer and its full capacity. -/
theorem SigningBody.limit (old : SigningOriginal body m (signingSP + 72)) :
    SigningBody body (storeLE 8 m (signingSP + 112) value) (signingSP + 72)
      TxCopy.inputTable (word body.inputs.val.length) (word body.inputs.val.length) value := by
  obtain ⟨v, ptr, count, cap, dst, _, room, lock⟩ := old
  constructor
  all_goals simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  exacts [v, ptr, count, cap, dst, Scan.read_eight _ _ _, room, lock]

/-- NONE and SINGLE are disjoint even for methods with high bits set. -/
theorem signingSeparate (single : isSingle method.toUInt32) :
    ¬ isNone method.toUInt32 := by
  simp only [isSingle, isNone, beq_iff_eq] at single ⊢
  rw [single]
  decide

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
