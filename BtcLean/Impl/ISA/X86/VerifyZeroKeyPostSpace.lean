import BtcLean.Impl.ISA.X86.VerifyZeroKeyPost
import BtcLean.Impl.ISA.X86.VerifyNullPostKey

/-!
  # Allocations behind the operands of a false CHECKSIG

  Only a nonempty signature owns bytes. The physical array and the
  reader remain allocated while both operands are discarded.

  Checked claims:
  * The signature is separate from the array, the reader and the backup.
  * An empty signature needs no allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {hash signature : List UInt8} {flags : Script.Flags} {origin done first t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The physical four-slot array is separate from the caller. A
nonempty signature owns the first payload outside both of them. -/
theorem ZeroKeyPost.resources (h : ZeroKeyPost flags hash signature origin done) :
    (signature ≠ [] → DataAllocation (withRegion live (Core.SequencePool.headers 4) 96)
      permissions (Core.SequencePool.payload 0) signature.length) ∧
    DataAllocation live permissions (Core.SequencePool.headers 4) 96 := by
  obtain ⟨_, owned, slots⟩ := h.stack.storage
  refine ⟨fun some => ?_, Core.StackItems.restrictFresh slots fun _ x => .inl x⟩
  have data := (owned.extended slots).fresh List.mem_cons_self
    (List.length_pos_of_ne_nil some)
  rwa [ite_eq_right some] at data

/-- At the signature release, the array, reader and backup do not
overlap it. The reader remains separate from all of them. -/
theorem ZeroKeyPost.allocations (h : ZeroKeyPost flags hash signature origin done) :
    (signature ≠ [] → DataAllocation (withRegion
        (withRegion reserved (Core.SequencePool.headers 4) 96) (reader 20) 20)
      permissions (Core.SequencePool.payload 0) signature.length) ∧
    DataAllocation (withRegion reserved (Core.SequencePool.headers 4) 96)
      permissions (reader 20) 20 := by
  constructor
  · intro some
    have own := h.resources.1 some
    have gap := own.apart (Core.StackItems.regionSpan live
      (by decide : (Core.SequencePool.headers 4).toNat + 96 ≤ 2 ^ 64))
    have bound : signature.length ≤
        (Core.SequencePool.headers 4 - Core.SequencePool.payload 0).toNat := by
      simpa using gap 0 (by decide)
    have fit : (Core.SequencePool.payload 0).toNat + signature.length ≤ 2 ^ 64 := own.2.2.2.1.le
    have before : (Core.SequencePool.payload 0).toNat + signature.length ≤
        (Core.SequencePool.headers 4).toNat :=
      (Nat.add_le_add_left bound _).trans (by decide)
    have backup : DisjointRead vector 4096 (Core.SequencePool.payload 0) signature.length :=
      separate (by decide) fit (.inr (before.trans (by decide)))
    have stream : DisjointRead (reader 20) 20 (Core.SequencePool.payload 0) signature.length :=
      separate (by decide) fit (.inr (before.trans (by decide)))
    refine Core.StackItems.restrictFresh
      (Core.StackItems.extendFresh (Core.StackItems.extendFresh own backup) stream) ?_
    intro a x
    rcases x with ((old | saved) | hdr) | buf
    · exact .inl (.inl (.inl old))
    · exact .inl (.inr saved)
    · exact .inl (.inl (.inr hdr))
    · exact .inr buf
  have fresh := Core.SequencePool.reader_fresh (cap := 0) (n := 20) (live := live)
    access (fun _ low => lt_trans low (by decide)) (by decide) (by decide) (by decide)
  exact Core.StackItems.extendFresh
    (Core.StackItems.extendFresh fresh (separate (by decide) (by decide) (by decide)))
    (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
