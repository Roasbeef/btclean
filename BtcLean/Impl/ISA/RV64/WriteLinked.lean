import BtcLean.Impl.ISA.RV64.LinkedMore
import BtcLean.Impl.ISA.RV64.WriteByteRun
import BtcLean.Impl.ISA.RV64.WriteRun
import BtcLean.Impl.ISA.RV64.WriteRuns

/-!
  # The linked methods Write and WriteByte on RV64

  The two methods, grow, growSlice and its deferred function run as machine
  code. Only the allocator, memmove, memclrNoHeapPointers and gorecover belong to
  the library.

  Checked claims:
  * The linked code gives the facts that the callers of the methods use.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.BufferGrow (stored_of)
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d most fee : Nat}
  {I K : Word → Prop} {code m : Memory}

/-- The code and the services for a caller with more inputs. -/
theorem BufferGrow.Needs.widen (h : BufferGrow.Needs p lib H d K code) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = code x) : BufferGrow.Needs p lib H d I m :=
  { h with
    texts := fun t mem => (h.texts t mem).more sub same
    byte := h.byte.more sub same
    quiet := h.quiet.more sub same }

/-- The linked code gives the facts that its callers need. -/
theorem BufferGrow.Needs.runs (needs : BufferGrow.Needs p lib H d K code)
    (write : Linked p K code (btcdRV64BufferWriteBase, btcdRV64BufferWrite))
    (byte : Linked p K code (btcdRV64BufferWriteByteBase, btcdRV64BufferWriteByte))
    (deep : 256 + d ≤ depth) (small : most < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * most), H.charge k ≤ fee) :
    WriteRuns p lib H depth most fee K code where
  write I start ptr cap msg input s sub same enter held few room size _ source clear bytes :=
    (BufferWrite.write_run enter (write.more sub same) (needs.widen sub same) deep rfl rfl size
      held few small price room source (stored_of (by omega) (size ▸ bytes)) clear).mono
      fun t ⟨back, _, err, _, grown, effect⟩ => ⟨back, err, grown, effect⟩
  byte I start ptr cap msg s sub same enter held few room :=
    BufferWriteByte.byte_run enter (byte.more sub same) (needs.widen sub same) (by omega) rfl held
      few small price room

end BtcLean.Impl.ISA.RV64
