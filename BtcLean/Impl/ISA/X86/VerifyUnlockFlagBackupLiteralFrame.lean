import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCommitment

/-!
  # Protected reads across the literal and comparison

  The reader owns three output fields. The interpreter may
  update the operation count, position, active spill and main
  stack end. These changes avoid all four signature-check inputs,
  the P2SH selector, the backup header and the saved allocation.

  Checked claims:
  * The two position increments and both reader calls preserve these reads.
  * Preserving the reads keeps the original flags and saved pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)

variable {m out heap : Memory} {flags : Script.Flags} {signature key : List UInt8}
  {r : Nat → Word} {a : Word}

/-- These live and saved reads avoid the child frame, operation
counter, position, spill, reader outputs, main header and status word. -/
def LiteralReadAt (a : Word) (n : Nat) : Prop :=
  Span reserved a n ∧ DisjointRead (scratchAt (sp - 8)) 4104 a n ∧
    DisjointRead (sp + 100#64) 4 a n ∧
    DisjointRead (sp + 108#64) 204 a n ∧ DisjointRead (sp + 1984#64) 24 a n ∧
    DisjointRead (registers 9) 4 a n

/-- Protected reads agree before and after the interpreter step. -/
def LiteralKeeps (m out : Memory) : Prop :=
  ∀ a n, LiteralReadAt a n → readLE out a n = readLE m a n

/-- Adjacent transitions preserve the same protected reads. -/
theorem LiteralKeeps.trans (h : LiteralKeeps m heap) (next : LiteralKeeps heap out) :
    LiteralKeeps m out := fun a n gap => (next a n gap).trans (h a n gap)

/-- Advancing the opcode position retains all protected reads. -/
theorem LiteralKeeps.advance (mem : out = Eval.increment m sp) : LiteralKeeps m out := by
  intro a n gap
  rw [mem]
  exact (gap.2.2.2.1.storeField 0 4 (by decide)).read_store _ _

/-- The operation charge leaves the signature-check inputs and
the saved stack unchanged. -/
theorem LiteralKeeps.charge (mem : out = Eval.charge m sp) : LiteralKeeps m out := by
  intro a n gap
  rw [mem]
  exact gap.2.2.1.read_store _ _

/-- A reader with the saved interval in its live set preserves
the caller outside its three output fields. -/
theorem LiteralKeeps.reader (keep : Eval.Payload.Kept reserved low sp m out) :
    LiteralKeeps m out := by
  intro a n gap
  have fields := gap.2.2.2.1
  exact keep _ _ gap.1 (gap.2.1.storeField 3968 136 (by decide))
    (fields.storeField 76 8 (by decide))
    (fields.storeField 72 4 (by decide)) (fields.storeField 180 24 (by decide))

/-- A low caller read outside each possible write is protected. -/
theorem LiteralReadAt.ofLive (span : Span live a n)
    (child : DisjointRead (scratchAt (sp - 8)) 4104 a n)
    (charge : DisjointRead (sp + 100#64) 4 a n)
    (op : DisjointRead (sp + 108#64) 204 a n)
    (main : DisjointRead (sp + 1984#64) 24 a n)
    (status : DisjointRead (registers 9) 4 a n) : LiteralReadAt a n :=
  ⟨reserved.low span, child, charge, op, main, status⟩

/-- The original checker, execution record, script origin and
full caller flag word survive each protected transition. -/
theorem LiteralKeeps.inputs (h : LiteralKeeps m out)
    (slots : Eval.InputSlots m sp data (r 1) r) : Eval.InputSlots out sp data (r 1) r := by
  unfold LiteralKeeps at h
  simp (disch := (apply LiteralReadAt.ofLive (held (by decide)) <;>
      exact separate (by decide) (by decide) (by decide))) only [Eval.InputSlots, h]
  exact slots

/-- The selector, separate outer header and both saved items
still describe the original caller's flag choice. -/
theorem LiteralKeeps.saved (h : LiteralKeeps m out)
    (saved : SavedCopy flags signature key m) : SavedCopy flags signature key out := by
  unfold LiteralKeeps at h
  refine ⟨?_, ?_, fun bit => (saved.2.2 bit).preserve ?_⟩
  · rw [h _ _ (LiteralReadAt.ofLive (held (by decide)) _ _ _ _ _)]
    · exact saved.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := (apply LiteralReadAt.ofLive (held (by decide)) <;>
      exact separate (by decide) (by decide) (by decide))) only [Output.Header, h]
    exact saved.2.1
  intro a k area gap
  exact h _ _ ⟨area, gap _ _ (held (by decide)), gap _ _ (held (by decide)),
    gap _ _ (held (by decide)), gap _ _ (held (by decide)), gap _ _ (held (by decide))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
