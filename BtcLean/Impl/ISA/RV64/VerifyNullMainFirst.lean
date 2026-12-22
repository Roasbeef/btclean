import BtcLean.Impl.ISA.RV64.VerifyStackCursor

/-!
  # Selecting the first allocated RV64 payload after OP_0

  The main stack can begin with a null signature even when the next
  payload is allocated. The active destructor loads both pointers before
  the first delete request.

  Checked claims:
  * The original cursor advances once on the null branch with no service call.
  * The next header supplies the selected pointer and the same stopping address.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array ptr : Word} {capacity : Nat}
  {s : State} {rest : Items} {bytes : List UInt8}

/-- After the destructor skips a null first slot, it selects the
second slot and retains the original end cursor and caller frame. -/
theorem Pending.afterInitialNull {endPtr : Word}
    (h : Pending p (withRegion live array (24 * capacity)) s.mem
      (array + 24) ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Output.Header s.mem (sp + 56) array endPtr
      (array + word (24 * capacity))) (more : array ≠ endPtr) (next : array + 24 ≠ endPtr)
    (read : DataAccess p.readable array 8) (zero : readLE s.mem array 8 = 0) :
    CheckedArrives p s (SelectedPayload base sp guard verdict (array + 24)
      endPtr ptr r s.mem) := by
  have start : CheckedArrives p s (fun t =>
      t.pc = base + 424 ∧ t.mem = s.mem ∧ Leaving r sp guard verdict t.regs) := by
    rcases entry with ⟨pc, first, last⟩ | pc
    · have step := skipCopy env.code.1 state first last env.code.2.1
      rw [← pc] at step
      exact step
    exact ⟨_, .refl, pc, rfl, state⟩
  obtain ⟨⟨site, rs, out⟩, path, here, same, held⟩ := start
  dsimp only at here same held
  subst site out
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have last := stack.2.1
  rw [BitVec.add_assoc] at last
  obtain ⟨⟨pc, rs, m⟩, skip, atNext, kept, leave, cur, stop, _⟩ :=
    destroyFirst env.code.1 env.frame.1 aligned held stack.1 last more read zero env.code.2.1
  change pc = base + 448 at atNext
  dsimp only at kept leave cur stop
  subst pc m
  obtain ⟨t, select, target, mem, frame, atSlot, endAt, value⟩ :=
    destroyNext env.code.1 leave cur stop next h.access.1 h.entries.head.1.1 env.code.2.1
  rw [ite_eq_right h.owned.head.2.1.1] at target
  exact ⟨t, path.trans (skip.trans select), target, mem, frame, atSlot, endAt, value⟩

end BtcLean.Impl.ISA.RV64.Verify
