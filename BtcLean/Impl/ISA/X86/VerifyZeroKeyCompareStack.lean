import BtcLean.Impl.ISA.X86.VerifyZeroKeyCompareControl
import BtcLean.Impl.ISA.X86.VerifyUnlockCompareStack

/-!
  # Removing an operand while retaining a null slot

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * A linked stack pop preserves the occupied prefix and all its nonempty payloads.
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

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

variable {bytes : List UInt8}

private theorem intoMore {extra : Items} (x : Word) (h : withItems live items x) :
    withItems live (items ++ extra) x := by
  rcases h with original | ⟨item, member, valid⟩
  · exact .inl original
  exact .inr ⟨item, List.mem_append_left _ member, valid⟩

/-- The comparison pop updates the occupied end to the prefix
length while retaining the full allocation and every earlier byte. -/
theorem popZeroKeyStack (old : ItemStack permissions live m sp array 4 (items ++ [(ptr, bytes)]))
    (remains : items ≠ [])
    (mem : heap = Eval.Equal.popped m sp (sp + 1984#64) (stackEnd array items) ret) :
    ItemStack permissions live heap sp array 4 items := by
  have fits : items.length ≤ 4 := by
    have full := old.fits
    simp only [List.length_append, List.length_cons, List.length_nil] at full
    omega
  have slots : DataAllocation (withItems live items) permissions array 96 :=
    restrictFresh old.storage.2.2 intoMore
  have owned : Core.StackItems.Backed live (GetOp.UserPermit permissions.readable)
      (GetOp.UserPermit permissions.writable) items := old.storage.2.1.prefix
  have contents : Contents m array items := by
    intro i hi
    have h := old.storage.1 i (by simp; omega)
    simpa only [List.getElem_append_left hi] using h
  have keep (a : Word) (n : Nat) (away : ∀ b k, Span live b k → DisjointRead b k a n) :
      readLE heap a n = readLE m a n := by
    have lo := away (sp - 8) 8 (held (by decide))
    have hi := away (sp + 1984#64 + 8) 8 (held (by decide))
    rw [mem, Eval.Equal.popped, lo.read_store, hi.read_store]
  refine ⟨remains, fits, ?_, contents.after (Core.StackItems.headersOfReads ?_)
    (owned.protectedReads (fun _ _ _ => keep _ _)), owned, slots⟩
  · have link : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    have base : DisjointRead (sp + 1984#64 + 8) 8 (sp + 1984#64) 8 :=
      separate (by decide) (by decide) (by decide)
    have limit : DisjointRead (sp + 1984#64 + 8) 8 (sp + 1984#64 + 16) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [mem, Eval.Equal.popped]
    apply Core.Output.Header.after _ (fun i hi => (link.field i 8 hi).read_store _ _)
    exact ⟨(base.read_store _ _).trans old.header.1, Btcd.RiscV.readLE_store64 _ _ _,
      (limit.read_store _ _).trans old.header.2.2⟩
  intro i n bound
  exact keep _ _ fun _ _ span => (old.apart span).field i n
    (bound.trans (Nat.mul_le_mul_left 24 fits))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
