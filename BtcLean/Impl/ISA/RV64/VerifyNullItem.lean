import BtcLean.Impl.ISA.RV64.VerifyNullTailReturn
import BtcLean.Impl.ISA.RV64.VerifyVerdict

/-!
  # Returning after a single null stack element

  After a false CHECKSIG, the array still has its original capacity.
  The sole item has no allocation. The destructor can skip directly
  to releasing the array without a payload request.

  Checked claims:
  * The checked execution makes exactly the array release with its
    original size and returns the saved verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array : Word} {capacity : Nat}
  {response : State → Option State} {s : State}

/-- Whether or not Core saved a copy, the single null payload needs
only the array release. The caller then receives the verdict. -/
theorem finishNullItemFrom (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Output.Header s.mem (sp + 56) array (array + 24) (array + word (24 * capacity)))
    (read : DataAccess p.readable array 8) (empty : readLE s.mem array 8 = 0)
    (slots : Heap.Fresh live p.readable p.writable 0 0 array (24 * capacity))
    (runtime : StackReleases p live response base sp array capacity [] s) :
    ∃ back, StackDeleted p live response base sp array capacity [] s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  have start : CheckedArrives p s (fun t =>
      t.pc = base + 424 ∧ t.mem = s.mem ∧ Leaving r sp guard verdict t.regs) := by
    rcases entry with ⟨pc, first, last⟩ | pc
    · have step := skipCopy env.code.1 state first last env.code.2.1
      rw [← pc] at step
      exact step
    exact ⟨_, .refl, pc, rfl, state⟩
  obtain ⟨a, path, next, mem, held⟩ := start
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have last := stack.2.1
  rw [BitVec.add_assoc] at last
  have more : array ≠ array + 24 := by simp
  obtain ⟨u, steps, site, same, leave, cur, stop, _⟩ :=
    destroyFirst env.code.1 env.frame.1 aligned held stack.1 last more read empty env.code.2.1
  rw [← next, ← mem] at steps
  have trace : CheckedTrace p s u := path.trans steps
  change u.pc = base + 448 at site
  have before (call : State)
      (req : Request p base sp 472 array (word (24 * capacity)) u call) :
      Request p base sp 472 array (word (24 * capacity)) s call :=
    ⟨trace.trans req.1, same ▸ req.2.1, req.2.2⟩
  have after : Cleanup p live base sp guard canary r u.mem := same.symm ▸ env
  have limit := stack.2.2
  rw [BitVec.add_assoc] at limit
  rw [StackReleases] at runtime
  obtain ⟨back, ⟨call, req, reply, kept⟩, done⟩ :=
    returnArray after site leave (same.symm ▸ stack.1) (same.symm ▸ limit) cur stop slots.1.1
      (fun call arg => runtime slots.1.2.2 call (before call arg))
  rw [same] at done
  exact ⟨back, by rw [StackDeleted]; exact ⟨call, before call req, reply, kept⟩, done⟩

/-- When the only payload is null, the verifier skips its release,
deletes the original array and returns the saved verdict. -/
theorem finishNullItem (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 380) (ready : Ready r sp guard verdict s.regs)
    (stack : Output.Header s.mem (sp + 56) array (array + 24) (array + word (24 * capacity)))
    (read : DataAccess p.readable array 8) (empty : readLE s.mem array 8 = 0)
    (slots : Heap.Fresh live p.readable p.writable 0 0 array (24 * capacity))
    (runtime : StackReleases p live response base sp array capacity [] s) :
    ∃ back, StackDeleted p live response base sp array capacity [] s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  exact finishNullItemFrom env (.inl ⟨pc, ready.2⟩) ready.1 stack read empty slots runtime

end BtcLean.Impl.ISA.RV64.Verify
