import BtcLean.Impl.ISA.X86.VerifyUnlockSigObjects

/-!
  # The x86-64 EvalChecksig saves at the nested call

  The checker, version, guard and callee saves are all separate
  from the copied bytes, the second CScript and its return link.

  Checked claims:
  * All six saved register values still belong to this helper entry.
  * The base version, checker pointer and guard are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.CheckSig
variable {s : State}

/-- The six saved words still hold the incoming registers. -/
def HelperSaved (m : Memory) (r : Nat → Word) : Prop :=
  readLE m (helperSP + 136) 8 = r 3 ∧ readLE m (helperSP + 144) 8 = r 5 ∧
  readLE m (helperSP + 152) 8 = r 12 ∧ readLE m (helperSP + 160) 8 = r 13 ∧
  readLE m (helperSP + 168) 8 = r 14 ∧ readLE m (helperSP + 176) 8 = r 15

/-- All six registers saved below the EvalChecksig link and the
guard in the last local slot agree with their original values. -/
theorem BuilderPath.saved (path : BuilderPath s t) :
    HelperSaved t.mem s.regs ∧
      readLE t.mem (helperSP + 120) 8 = readLE t.mem (0x6000 + 40) 8 := by
  rw [show readLE t.mem (0x6000 + 40) 8 = readLE s.mem (0x6000 + 40) 8 from
    path.frame _ _ (separate (by decide) (by decide) (by decide))]
  simp (disch := first | apply separate <;> decide | fail) only
    [HelperSaved, path.kept, localScript, inlineMemory, activated, prologue,
      DisjointRead.read_store, Scan.read_eight, true_and]

/-- The same checker pointer and version zero are available for the
later base-version checks. -/
theorem BuilderPath.mode (path : BuilderPath s t) :
    readLE t.mem helperSP 8 = 0x4800 ∧ readLE t.mem (helperSP + 44) 4 = 0 := by
  constructor
  · simp (disch := first | apply separate <;> decide | fail) only
      [path.kept, localScript, inlineMemory, activated, DisjointRead.read_store, Scan.read_eight]
  rw [← Next.readFour]
  simp (disch := first | apply separate <;> decide | fail) only
    [path.kept, localScript, inlineMemory, DisjointRead.read_store, Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
