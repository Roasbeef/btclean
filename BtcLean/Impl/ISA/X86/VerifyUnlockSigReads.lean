import BtcLean.Impl.ISA.X86.VerifyUnlockPopMatch

/-!
  # The interpreter fields outside the final token writes

  The position increment, reader and opcode charge have separate write
  sets. Together they preserve the verifier, the locking input and all
  other live interpreter fields.

  Checked claims:
  * `SigReads` composes these effects and retains both callers.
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

/-- Reads preserved across the position update, token read and operation
count increment, outside the precise fields each of those steps updates. -/
def SigReads (m heap : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (scratchAt (sp - 8)) 4104 a n →
    DisjointRead (sp + 100#64) 4 a n → DisjointRead (sp + 108#64) 4 a n →
    DisjointRead (sp + 180#64) 4 a n → DisjointRead (sp + 184#64) 8 a n →
    DisjointRead (sp + 288#64) 24 a n → readLE heap a n = readLE m a n

/-- The frame is preserved across successive steps. -/
theorem SigReads.trans {mid : Memory} (first : SigReads m mid) (last : SigReads mid heap) :
    SigReads m heap := fun a n span gap ops pos opcode cursor head =>
  (last a n span gap ops pos opcode cursor head).trans
    (first a n span gap ops pos opcode cursor head)

/-- A position increment writes only its own field. -/
theorem SigReads.increment (m : Memory) : SigReads m (Eval.increment m sp) :=
  fun _ _ _ _ _ gap _ _ _ => gap.read_store _ _

/-- A counted opcode writes only the charge word. -/
theorem SigReads.charged (m : Memory) : SigReads m (Eval.charge m sp) :=
  fun _ _ _ _ gap _ _ _ _ => gap.read_store _ _

/-- The reader's live-field guarantee covers all five disjoint fields. -/
theorem SigReads.reader
    (keep : Eval.Payload.ReadKeeps (occupied live array 4 items) low sp m heap) :
    SigReads m heap :=
  fun a n span gap _ _ code iter head =>
    keep a n (span.mono fun _ h => .inl (.inl h)) (gap.storeField 3984 120 (by decide))
      iter code head

/-- The verifier and both sets of saved registers are outside all five fields. -/
theorem SigReads.caller (keep : SigReads m heap) (call : Caller m) : Caller heap := by
  apply call.after
  exact fun a n span gap body _ _ => keep a n span gap
    (body.storeField 100 4 (by decide)) (body.storeField 108 4 (by decide))
    (body.storeField 180 4 (by decide)) (body.storeField 184 8 (by decide))
    (body.storeField 288 24 (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The complete external locking-script view survives each step. -/
theorem SigReads.source (keep : SigReads m heap) (start : Source hash m) : Source hash heap := by
  apply start.after
  intro a n safe
  have body := safe.1.2.2.1
  exact keep a n safe.1.1 safe.2 (body.storeField 100 4 (by decide))
    (body.storeField 108 4 (by decide)) (body.storeField 180 4 (by decide))
    (body.storeField 184 8 (by decide)) (body.storeField 288 24 (by decide))

omit supplied in
/-- The disjoint words in the interpreter frame remain unchanged. -/
theorem SigReads.slot (keep : SigReads m heap) (off : Word) (j : Nat)
    (fit : off.toNat + j ≤ 1856)
    (ops : DisjointRead (sp + 100#64) 4 (sp + off) j)
    (pos : DisjointRead (sp + 108#64) 4 (sp + off) j)
    (op : DisjointRead (sp + 180#64) 4 (sp + off) j)
    (cursor : DisjointRead (sp + 184#64) 8 (sp + off) j)
    (header : DisjointRead (sp + 288#64) 24 (sp + off) j) :
    readLE heap (sp + off) j = readLE m (sp + off) j := by
  have outside : DisjointRead (scratchAt (sp - 8)) 4104 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  have safe := outside.field off.toNat j fit
  have area := (held (a := sp) (n := 1856) (by decide)).field off.toNat j fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at safe area
  exact keep _ _ area safe ops pos op cursor header

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
