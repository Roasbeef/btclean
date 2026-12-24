import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralKeep

/-!
  # The low end of the active checker stack

  The normal hash serialization nests a CompactSize writer under
  an output row. Its full scratch extends below that of the earlier
  hash calls. The fast path keeps its original protected range.

  Checked claims:
  * Either range protects the entire original 4104-byte call frame.
  * A live executable span lies outside both writable frames.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}


/-- The normal serializer extends the low end of the working area.
The top remains the stack pointer of the locking interpreter. -/
abbrev ScratchGap (deep : Bool) (a : Word) (n : Nat) : Prop :=
  DisjointRead (if deep then 0x26058 else scratchAt (sp - 8)) (if deep then 5480 else 4104) a n

/-- Neither scratch layout overlaps the original call frame of an
external read. -/
theorem ScratchGap.outer {deep : Bool} (gap : ScratchGap deep a n) :
    DisjointRead (scratchAt (sp - 8)) 4104 a n := by
  cases deep with
  | false => exact gap
  | true => exact gap.storeField 1376 4104 (by decide)

/-- External reads keep the same protected caller regions and
exclude just the stack used at the current depth. -/
def ExternalAt (deep : Bool) (a : Word) (n : Nat) : Prop :=
  Protected live low sp (registers 9) a n ∧ ScratchGap deep a n

/-- An external read at either depth is outside the earlier scratch. -/
theorem ExternalAt.outer {deep : Bool} (safe : ExternalAt deep a n) :
    External a n := ⟨safe.1, ScratchGap.outer safe.2⟩

/-- Neither stack encompasses executable bytes. -/
theorem ExternalAt.text (deep : Bool) (ex : UserSpan permissions.executable a n)
    (span : Span live a n) : ExternalAt deep a n := by
  refine ⟨(External.text ex span).1, Eval.Payload.textAway ?_ ex⟩
  cases deep <;> exact writable (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
