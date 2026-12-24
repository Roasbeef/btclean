import BtcLean.Impl.ISA.X86.VerifyZeroKeySigRead
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReady

/-!
  # The exhausted locking cursor

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The last reader operation keeps the operand slots and their array.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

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

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The last GetScriptOp returned with OP_CHECKSIG and the prior two
occupied slots. Its byte cursor points to the end of the script. -/
structure ZeroKeySigReady (hash : List UInt8) (array : Word) (items : Items)
    (next entry : State) : Prop where
  /-- The path includes the linked reader's checked RET. -/
  via : SigRead array items next entry
  /-- The linked interpreter remains mapped. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript entry.mem
  /-- The original script object and external fields are intact. -/
  source : Source hash entry.mem
  /-- The interpreter's control fields remain intact. -/
  fields : SigFields entry.mem
  /-- The stack still contains the original items. -/
  stack : ItemStack permissions live entry.mem sp array 4 items
  /-- The reader allocation remains live and separate. -/
  space : DataAllocation (Eval.Payload.Sequence.occupied live array 4 items) permissions (reader
    20) 20
  /-- Three opcodes have been charged so far. -/
  ops : (readLE entry.mem (sp + 100#64) 4).truncate 32 = 3
  /-- The read left the ordinal unchanged. -/
  pos : readLE entry.mem (sp + 108#64) 4 = readLE next.mem (sp + 108#64) 4

/-- Reading the final opcode preserves the caller's stack, control fields
and reader allocation. The count and position are unchanged. -/
theorem preservedZeroKeySigRead (h : SigRead array items next entry)
    (prior : ZeroKeySigLoop hash array items checked next)
    (size : hash.length = 20) : ZeroKeySigReady hash array items next entry := by
  obtain ⟨⟨_, out, run, _, step, eq⟩, _, _, _, keep, _⟩ := id h
  subst out
  obtain ⟨_, _, _, env⟩ := prior.source.inputs (off := 24) (n := 1)
    size (by decide) (by decide)
  have kept : Eval.Payload.Kept live low sp next.mem entry.mem :=
    fun _ _ span gap => keep _ _ (span.mono fun _ h => .inl (.inl h))
      (gap.storeField 16 120 (by decide))
  have same := kept.slot env.reserved env.copy.depth
  have main := prior.stack
  have slots : Eval.Payload.Initial.Slots permissions live next.mem (sp + 1984#64)
      items array 4 (reader 20) 20 :=
    ⟨List.length_pos_iff.mpr main.nonempty, main.fits, main.header, main.storage, prior.space⟩
  have stored : Eval.Payload.Initial.Entries permissions live entry.mem array 4 items :=
    slots.afterReads fun _ _ span gap =>
    keep.external span (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
  have stable := SigReads.reader keep
  refine ⟨h, Eval.preserve (run.tail step) prior.image
    (executable (by decide) (by decide +kernel)), SigReads.source stable prior.source,
    prior.fields.after stable, ⟨main.nonempty, main.fits, main.header.after ?_, stored⟩,
    prior.space, ?_, same _ _ (by decide) (by decide) (by decide)⟩
  · have lo : DisjointRead low 136 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    have hi : DisjointRead sp 1848 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    intro i bound
    exact kept.external ((held (by decide)).field i 8 bound)
      (lo.field i 8 bound) (hi.field i 8 bound)
  rw [same _ _ (by decide) (by decide) (by decide), prior.ops]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
