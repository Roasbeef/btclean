import BtcLean.Impl.ISA.RV64.VerifyNullTailReturn

/-!
  # Two null headers at the end of the RV64 active stack

  After comparing an empty public key with a different commitment,
  both the key and the failed comparison are null vectors.

  Checked claims:
  * Both null slots are loaded and skipped before the single array delete.
  * The destructor returns the original caller's verdict and preserves live memory.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array : Word} {capacity : Nat}
  {response : State → Option State} {s : State}

/-- The cursor at the first item advances over two final null
vectors and returns the stored verdict after releasing the array. -/
theorem NullTail.finishTwo
    (key : NullTail p (withRegion live array (24 * capacity)) s.mem (array + 24))
    (last : NullTail p (withRegion live array (24 * capacity)) s.mem (array + 24 + 24))
    (env : Cleanup p live base sp guard canary r s.mem)
    (bounds : ArrayBounds s.mem sp array capacity)
    (slots : Heap.Fresh live p.readable p.writable 0 0 array (24 * capacity))
    (stage : CheckedArrives p s (fun u =>
      u.pc = base + 448 ∧ u.mem = s.mem ∧ Leaving r sp guard verdict u.regs ∧
      u.regs 8 = array ∧ u.regs 9 = array + 24 + 24 + 24))
    (runtime : StackReleases p live response base sp array capacity [] s) :
    ∃ back, StackDeleted p live response base sp array capacity [] s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨u, first, start, mem, leave, cur, stop⟩ := stage
  have more : array + 24 ≠ array + 24 + 24 + 24 := by simp [BitVec.add_assoc]
  obtain ⟨v, step, pc, same, held, item, endAt, _⟩ :=
    destroyNext env.code.1 leave cur stop more key.access key.empty env.code.2.1
  rw [← start, ← mem] at step
  change v.pc = base + 448 at pc
  have before (call : State)
      (req : Request p base sp 472 array (word (24 * capacity)) v call) :
      Request p base sp 472 array (word (24 * capacity)) s call :=
    ⟨(first.trans step).trans req.1, same ▸ req.2.1, req.2.2⟩
  have current : NullTail p (withRegion live array (24 * capacity)) v.mem (array + 24 + 24) :=
    same.symm ▸ last
  rw [StackReleases] at runtime
  obtain ⟨back, ⟨call, req, reply, kept⟩, done⟩ :=
    current.finish (slot := array + 24) (same.symm ▸ env) (same.symm ▸ bounds) slots
      pc held item endAt (fun free call arg => runtime free call (before call arg))
  rw [same] at done
  exact ⟨back, by rw [StackDeleted]; exact ⟨call, before call req, reply, kept⟩, done⟩

/-- A null signature supplies the first checked increment without
calling delete. The stopping cursor includes two further slots. -/
theorem firstOfThreeNull
    (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Output.Header s.mem (sp + 56) array (array + 24 + 24 + 24)
      (array + word (24 * capacity)))
    (read : DataAccess p.readable array 8) (empty : readLE s.mem array 8 = 0) :
    CheckedArrives p s (fun u =>
      u.pc = base + 448 ∧ u.mem = s.mem ∧ Leaving r sp guard verdict u.regs ∧
      u.regs 8 = array ∧ u.regs 9 = array + 24 + 24 + 24) := by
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
  have more : array ≠ array + 24 + 24 + 24 := by simp [BitVec.add_assoc]
  obtain ⟨u, steps, site, same, leave, cur, stop, _⟩ :=
    destroyFirst env.code.1 env.frame.1 aligned held stack.1 last more read empty env.code.2.1
  rw [← next, ← mem] at steps
  exact ⟨u, path.trans steps, site, same, leave, cur, stop⟩

end BtcLean.Impl.ISA.RV64.Verify
