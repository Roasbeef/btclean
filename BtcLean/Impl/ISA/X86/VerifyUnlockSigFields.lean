import BtcLean.Impl.ISA.X86.VerifyUnlockSigReads

/-!
  # Control fields for the last locking-script read

  EQUALVERIFY already charged one operation. The frame at its entry
  still supplies the script end, reader references and active branch.

  Checked claims:
  * `PassedEqual.fields` recovers the control words from the checked path.
  * `SigFields.after` retains them across all three kinds of writes.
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

/-- The fields needed to read and dispatch the final token. -/
structure SigFields (m : Memory) : Prop where
  /-- Both reader arguments and its output vector are frame-relative. -/
  refs : Eval.References m sp
  /-- The locking script ends at the original end address. -/
  last : readLE m (sp + 144#64) 8 = data + 25
  /-- The current branch executes the final opcode. -/
  active : (readLE m (sp + 112#64) 4).truncate 32 = -1
  /-- The locking call uses the base signature version. -/
  version : (readLE m (sp + 168#64) 4).truncate 32 = 0
  /-- The stack is still the main stack. -/
  main : readLE m (sp + 160#64) 8 = sp + 1984#64
  /-- Errors go to the original output word. -/
  status : readLE m (sp + 152#64) 8 = registers 9
  /-- The alternate stack remains empty. -/
  alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The comparison charge and the Boolean preparation, test and
removal preserve the control words for the next token. -/
theorem PassedEqual.fields
    (pass : PassedEqual hash signature key array ptr address v u checked)
    (handler : EqualAt hash array items next entry v) : SigFields checked.mem := by
  have start := handler.read.frame
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (gap : DisjointRead (sp + 100#64) 4 (sp + off) k) :
      readLE checked.mem (sp + off) k = readLE entry.mem (sp + off) k := by
    rw [pass.reads.2 _ _ fit, handler.mem, Eval.charge, gap.read_store]
  constructor
  all_goals simp (disch := first | decide | exact separate (by decide) (by decide) (by decide))
    only [Eval.References, same]
  exacts [start.refs, start.last, handler.read.active, start.version, start.main, start.status,
    start.alt]

omit supplied in
/-- The position increment, reader and counted opcode leave these
control fields intact. -/
theorem SigFields.after (h : SigFields m) (keep : SigReads m heap) : SigFields heap := by
  constructor
  all_goals simp (disch := first | decide | exact separate (by decide) (by decide) (by decide))
    only [Eval.References, keep.slot]
  exacts [h.refs, h.last, h.active, h.version, h.main, h.status, h.alt]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
