import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualRead
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualReady

/-!
  # The empty-key interpreter before comparison

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The checked read leaves four entries including the null vector.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked interpreter has read OP_EQUALVERIFY and has yet to
charge it. The same reader allocation and all four operands are live. -/
structure ZeroKeyEqualReady (hash : List UInt8) (array : Word) (items : Items)
    (next entry : State) : Prop where
  /-- The original opcode read ended at +533. -/
  via : EqualRead array items next entry
  /-- The body, stack frame and prior charges survive. -/
  frame : ZeroKeyLiteralFrame hash entry.mem
  /-- The full main stack and all its payloads survive. -/
  stack : ItemStack permissions live entry.mem sp array 4 items
  /-- The reader buffer still lies outside all stack allocations. -/
  space : DataAllocation (Eval.Payload.Sequence.occupied live array 4 items) permissions (reader
    20) 20
  /-- The interpreter is executing this branch. -/
  active : (readLE entry.mem (sp + 112#64) 4).truncate 32 = -1
  /-- Reading does not advance the opcode position. -/
  pos : readLE entry.mem (sp + 108#64) 4 = readLE next.mem (sp + 108#64) 4
  /-- The cursor addresses the final opcode. -/
  rest : Core.ScriptRange entry.mem (data + 24) (data + 25) [172]
  /-- No allocation took place. -/
  supply : Supply entry.mem 4

/-- The successful reader RET keeps the prior stack, script and
frame available to the charged dispatch. -/
theorem preservedZeroKeyRead (h : EqualRead array items next entry)
    (prior : ZeroKeyEqualLoop hash array items checked next) (size : hash.length = 20) :
    ZeroKeyEqualReady hash array items next entry := by
  obtain ⟨⟨_, out, run, _, step, eq⟩, _, _, _, keep, _⟩ := id h
  subst out
  obtain ⟨_, _, r, env⟩ := prior.path.frame.source.inputs (off := 23) (n := 2)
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
  have outside {a : Word} {n : Nat} (safe : External a n) :
      readLE entry.mem a n = readLE next.mem a n :=
    kept.external safe.1.1 safe.1.2.1 (stackPrefix safe.1.2.2.1 (by decide))
  refine ⟨h, prior.path.frame.after (fun _ _ fit _ op hdr => same _ _ fit op hdr)
    (fun _ _ gap => outside gap), ⟨main.nonempty, main.fits, main.header.after ?_,
    stored⟩, prior.space, ?_, same _ _ (by decide) (by decide) (by decide),
    ?_, prior.supply.path (run.tail step)⟩
  · have lo : DisjointRead low 136 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    have hi : DisjointRead sp 1848 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    intro i bound
    exact kept.external ((held (by decide)).field i 8 bound)
      (lo.field i 8 bound) (hi.field i 8 bound)
  · rw [same _ _ (by decide) (by decide) (by decide), prior.path.active]
  have last := prior.rest.drop (k := 1) (by decide)
  change Core.ScriptRange next.mem (data + 24) (data + 25) [172] at last
  apply last.after
  intro i hi
  have src : External (data + 24) 1 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have eq := outside ⟨src.1.field i 1 hi, src.2.field i 1 hi⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
