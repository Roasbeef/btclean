import BtcLean.Impl.ISA.X86.VerifyStackBeforeNull
import BtcLean.Impl.ISA.X86.EvalPayloadFullItems

/-!
  # The x86-64 verifier destroys two payloads and a null result

  The two live unlocking payloads are released in order. The
  pointer in the third slot is null, so the remaining checked
  path makes just the final array request at full capacity.

  Checked claims:
  * The actual destructor reaches the caller with the saved
    verdict and live bytes outside its spill area intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr stop address : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes others : List UInt8}

private theorem prefixRetained {live : Word → Prop} {n : Nat}
    (held : Retained (withItems (withRegion live array n) rest) sp m out) :
    Retained live sp m out :=
  fun a k span gap => held a k (span.mono fun _ hx => .inl (.inl hx)) gap

/-- The nonempty pair and a null third pointer produce exactly
two payload releases and a single full-capacity array release
before the checked verifier RET. -/
theorem finishPairNull (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (pc : s.pc = base + 750) (state : Leaving sp array (array + 72) ok s.regs)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (storage : Eval.Payload.Appended p live s.mem array capacity [(ptr, bytes), (address, others)])
    (room : 3 ≤ capacity) (spills : Span live (sp + 1864#64) 104)
    (empty : readLE s.mem (array + 48) 8 = 0)
    (runtime : StackReleases p live response base sp array capacity
      [(ptr, bytes), (address, others)] s) :
    ∃ back, StackDeleted p live response base sp array capacity
        [(ptr, bytes), (address, others)] s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  let pair : Items := [(ptr, bytes), (address, others)]
  obtain ⟨data, owned, slots⟩ := storage
  have fit := slots.2.2.2.1
  have bound : 0 + 24 * pair.length ≤ 24 * capacity := by simp [pair]; omega
  have away := (slots.apart (prior pair spills)).flip
  have read : UserSpan p.readable array (24 * capacity) := slots.1.2.1
  have area := regionSpan live fit.le
  have pending : Pending p (withRegion live array (24 * capacity)) sp s.mem array pair :=
    ⟨owned.extended slots, data, by omega, by simpa using read.field 0 _ bound,
      by simpa using area.field 0 _ bound, by simpa using away.field 0 _ bound,
      fun _ _ member => ((owned.fresh member).apart spills).flip⟩
  have block : DataAllocation live p array (24 * capacity) :=
    restrictFresh slots fun _ hx => .inl hx
  obtain ⟨a, first, next, tls, leave, cur, f, one, pendingTail, releases⟩ :=
    pending.releaseBefore env (pending.firstBefore env pc state (by simp)) runtime
  obtain ⟨b, second, step, fs, endAt, item, g, two, _, arrayRelease⟩ :=
    pendingTail.releaseBefore f (pendingTail.nextBefore f next leave cur (by simp)) releases
  have gap := away.field 48 8 (by omega)
  have tail : readLE b.mem (array + 48) 8 = 0 := by
    exact (two _ _ (prior _ (area.field 48 8 (by omega))) gap).trans
      ((one _ _ (prior _ (area.field 48 8 (by omega))) gap).trans empty)
  have stopped : Leaving sp array (array + 24 + 24 + 24) ok b.regs := by
    rw [BitVec.add_assoc array, BitVec.add_assoc array]
    exact endAt
  have last : readLE b.mem (array + 24 + 24) 8 = 0 := by rw [BitVec.add_assoc]; exact tail
  have load : UserSpan p.readable (array + 24 + 24) 8 := by
    rw [BitVec.add_assoc]
    exact read.field 48 8 (by omega)
  have small := prefixRetained one
  have large := prefixRetained two
  have capacityAt := (large.slot f.frame 2000#64 (by decide) (by decide)).trans
    ((small.slot env.frame 2000#64 (by decide) (by decide)).trans limit)
  obtain ⟨back, done, before, final, run, decode, retStep, link, thread, regs, value, kept⟩ :=
    g.finishNull step stopped item load last capacityAt block arrayRelease
  refine ⟨back, ?_, before, final, run, decode, retStep, link, thread.trans (fs.trans tls),
    regs, value, fun a n span gap => (kept a n span gap).trans
      ((large a n span gap).trans (small a n span gap))⟩
  rw [StackDeleted]
  refine ⟨a, first, ?_⟩
  rw [StackDeleted]
  exact ⟨b, second, done⟩

end BtcLean.Impl.ISA.X86.Verify
