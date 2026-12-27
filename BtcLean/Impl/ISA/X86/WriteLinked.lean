import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.WriteByteRun
import BtcLean.Impl.ISA.X86.WriteRuns

/-!
  # The linked methods Write and WriteByte on x86-64

  The two methods, grow, growSlice and its deferred function run as machine
  code. Only the allocator, memmove, memclrNoHeapPointers and gorecover belong to
  the library.

  Checked claims:
  * The linked code gives the facts that the callers of the methods use.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d most fee : Nat}
  {I K : Word → Prop} {code m : Memory}

/-- The code and the services for a caller with more inputs. -/
theorem BufferGrow.Needs.widen (h : BufferGrow.Needs p lib H d K code) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = code x) : BufferGrow.Needs p lib H d I m :=
  have both : ∀ x, K x → I x ∧ m x = code x := fun x mem => ⟨sub x mem, same x mem⟩
  { h with
    texts := fun t mem => (h.texts t mem).steady both
    byte := h.byte.steady both
    barrier := h.barrier.mono fun x mem => ⟨mem.1, sub x mem.2⟩
    off := (read_steady h.barrier both).trans h.off }

/-- The linked code gives the facts that its callers need. -/
theorem BufferGrow.Needs.runs (needs : BufferGrow.Needs p lib H d K code)
    (write : Linked p K code (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite))
    (byte : Linked p K code (btcdAMD64BufferWriteByteBase, btcdAMD64BufferWriteByte))
    (deep : 288 + d ≤ depth) (small : most < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * most), H.charge k ≤ fee) :
    WriteRuns p lib H depth most fee K code where
  write I start ptr cap msg input s sub same enter held few room size _ source clear bytes := by
    have both : ∀ x, K x → I x ∧ start x = code x := fun x mem => ⟨sub x mem, same x mem⟩
    refine (BufferWrite.write_run enter (write.steady both) (needs.widen sub same) deep rfl rfl size
      held few small price room source (BufferGrow.stored_of (by omega) (size ▸ bytes)) clear).mono
      fun t ⟨back, _, err, _, grown, effect⟩ => ⟨back, err, grown, effect⟩
  byte I start ptr cap msg s sub same enter held few room :=
    BufferWriteByte.byte_run enter (byte.steady fun x mem => ⟨sub x mem, same x mem⟩)
      (needs.widen sub same) (by omega) rfl held few small price room

end BtcLean.Impl.ISA.X86
