import BtcLean.Impl.ISA.RV64.VerifyNullTail

/-!
  # Freeing the header array after a null slot

  The branch around delete starts another cursor increment. Fold
  that checked branch into the request for deletion of the array.

  Checked claims:
  * An empty final element cannot supply a payload delete.
  * The array release uses its original capacity and returns the saved verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- The last empty element is skipped. The next release is the
array itself at its original capacity, followed by the checked
return to the verifier's caller. -/
theorem NullTail.finish
    (h : NullTail p (withRegion live array (24 * capacity)) s.mem (slot + 24))
    (env : Cleanup p live base sp guard canary r s.mem)
    (bounds : ArrayBounds s.mem sp array capacity)
    (slots : Heap.Fresh live p.readable p.writable 0 0 array (24 * capacity))
    (pc : s.pc = base + 448) (leave : Leaving r sp guard verdict s.regs)
    (cur : s.regs 8 = slot) (stop : s.regs 9 = slot + 24 + 24)
    (runtime : StackReleases p live response base sp array capacity [] s) :
    ∃ back, StackDeleted p live response base sp array capacity [] s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨u, path, site, same, held, item, endAt⟩ := h.skip env pc leave cur stop
  have before (call : State)
      (req : Request p base sp 472 array (word (24 * capacity)) u call) :
      Request p base sp 472 array (word (24 * capacity)) s call :=
    ⟨path.trans req.1, same ▸ req.2.1, req.2.2⟩
  have after : Cleanup p live base sp guard canary r u.mem := same.symm ▸ env
  have fields : ArrayBounds u.mem sp array capacity := same.symm ▸ bounds
  rw [StackReleases] at runtime
  obtain ⟨back, ⟨call, req, reply, kept⟩, done⟩ :=
    returnArray after site held fields.1 fields.2 item endAt slots.1.1
      (fun call arg => runtime slots.1.2.2 call (before call arg))
  rw [same] at done
  exact ⟨back, by rw [StackDeleted]; exact ⟨call, before call req, reply, kept⟩, done⟩

end BtcLean.Impl.ISA.RV64.Verify
