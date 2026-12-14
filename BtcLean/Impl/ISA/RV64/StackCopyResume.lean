import BtcLean.Impl.ISA.RV64.StackCopyRelease

/-!
  # Returning from the RV64 stack growth path

  Once the old vector headers have moved, the release may change
  their original storage. The saved registers, guard, new allocation
  and other live ranges must survive the call.

  Checked claims:
  * The linked target is the pinned sized delete at the same bias.
  * After one reached release and its ABI response the helper installs
    the new stack, checks its guard and returns to its caller.
  * Reads protected across the release and disjoint from the stack
    object retain the values present after relocation.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary beginPtr dest slot : Word} {count : Nat}
  {m : Memory} {r regs : Nat → Word}

/-- The reciprocal word and sized delete target share the stack
helper's relocation bias. -/
theorem releaseAddresses (bias : Word) :
    let base := bias + coreRV64StackCopyBase
    base + 0x2f6bd2 = bias + coreRV64VectorOverflowBase ∧
    base + 0x259900 = bias + coreRV64SizedDeleteBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

/-- The checked machine path reaches the mapped deallocator with
the old base, its byte size, an aligned stack and the return link. -/
def ReleaseRequest (p : Permissions) (base sp beginPtr : Word) (count : Nat)
    (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = base + 0x259900 ∧ Text.Mapped t.pc coreRV64SizedDelete t.mem ∧
  TextAccess p t.pc coreRV64SizedDelete.size ∧ t.regs 1 = base + 356 ∧
  t.regs 2 = sp ∧ sp.toNat % 16 = 0 ∧ t.regs 10 = beginPtr ∧ beginPtr ≠ 0 ∧
  t.regs 11 = word (24 * count)

/-- A reached release of the old array preserves the integer ABI
and the specified live bytes. -/
def ReleaseRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp beginPtr : Word) (count : Nat) (s : State) : Prop :=
  ∀ call, ReleaseRequest p base sp beginPtr count s call →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- One checked request and one matching external reply connect
the machine state after relocation to the linked continuation. -/
def ViaRelease (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp beginPtr : Word) (count : Nat) (s back : State) : Prop :=
  ∃ call, ReleaseRequest p base sp beginPtr count s call ∧
    response call = some back ∧ GetOp.Resumes live call back

/-- The checked helper frees the previous storage, publishes the
new array and returns with the original registers restored. -/
theorem returns_moved
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (ex : TextAccess p base coreRV64StackCopy.size)
    (code : Span live base coreRV64StackCopy.size)
    (extra : DataAccess p.readable (base + 0x2f6bd2#64) 8)
    (image : Text.Mapped (base + 0x2f6bd2#64) coreRV64VectorOverflow m)
    (del : Text.Mapped (base + 0x259900) coreRV64SizedDelete m)
    (fetch : TextAccess p (base + 0x259900) coreRV64SizedDelete.size)
    (nonzero : beginPtr ≠ 0) (pos : 0 < count) (bound : count ≤ 1000)
    (stack : DataAccess p.readable (r 10 + 16) 8)
    (limit : readLE m (r 10 + 16) 8 = beginPtr + word (24 * count))
    (held : Moving sp guard beginPtr (beginPtr + word (24 * count)) (word (2 * count)) dest
      (beginPtr + word (24 * count)) slot r regs)
    (write : Span p.writable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (read : Span p.readable sp 112) (frame : Span live sp 112)
    (apart : DisjointRead sp 112 (r 10) 24) (aligned : sp.toNat % 16 = 0)
    (top : r 2 = sp + 112) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (key : Span live guard 8)
    (outside : DisjointRead (r 10) 24 guard 8) (check : readLE m guard 8 = canary)
    (save : Saved m sp canary r)
    (runtime : ReleaseRuntime p live response base sp beginPtr count ⟨base + 230, regs, m⟩) :
    ∃ back, ViaRelease p live response base sp beginPtr count ⟨base + 230, regs, m⟩ back ∧
      Returns p back (fun t =>
        t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
        Output.Header t.mem (r 10) dest (dest + word (24 * (count + 1)))
          (dest + word (24 * (2 * count))) ∧
        ∀ a k, Span live a k → DisjointRead (r 10) 24 a k → readLE t.mem a k = readLE m a k) := by
  obtain ⟨⟨pc, rs, mem⟩, trace, address, ret, arg, size, kept, cap, obj, start, stop, same⟩ :=
    releaseOld mapped extra image nonzero pos bound stack limit held ex
  dsimp only at address ret arg size kept cap obj start stop same
  subst pc mem
  have ask : ReleaseRequest p base sp beginPtr count ⟨base + 230, regs, m⟩
      ⟨base + 0x259900, rs, m⟩ :=
    ⟨trace, rfl, del, fetch, ret, kept.1, aligned, arg, nonzero, size⟩
  obtain ⟨⟨addr, next, heap⟩, reply, resume⟩ := runtime _ ask
  have pc := resume.1.trans ret
  dsimp only at pc
  subst addr
  refine ⟨_, ⟨_, ask, reply, resume⟩, ?_⟩
  obtain ⟨_, abi, stable⟩ := resume
  dsimp only at abi
  change Tokenizer.Keeps live m heap at stable
  have retained : Kept sp guard r next := by
    simp (disch := decide) only [Kept, abi]
    exact kept
  obtain ⟨⟨pc, after, out⟩, run, stopped, state, header, writes⟩ :=
    installMoved (stable.mapped code mapped) write sa retained
      ((abi _ (by decide)).trans cap) ((abi _ (by decide)).trans obj)
      ((abi _ (by decide)).trans start) ((abi _ (by decide)).trans stop) ex
  dsimp only at stopped state header writes
  subst pc
  have preserve (a : Word) (k : Nat) (span : Span live a k)
      (away : DisjointRead (r 10) 24 a k) : readLE out a k = readLE m a k :=
    (writes a k away).trans (stable.read span)
  have sameWord (off : Word) (hi : off.toNat + 8 ≤ 112) :
      readLE out (sp + off) 8 = readLE m (sp + off) 8 :=
    preserve _ _ (by simpa using frame.field off.toNat 8 hi)
      (by simpa using apart.flip.field off.toNat 8 hi)
  have saved : Saved out sp canary r := by
    simp (disch := decide) only [Saved, sameWord]
    exact save
  apply Returns.prepend run
  obtain ⟨before, t, path, atRet, step, target, restored, eq⟩ :=
    cleanup (run.mapped (stable.mapped code mapped) ex.2) read (by omega) top link
      valid ((preserve _ _ key outside).trans check) saved state ex
  exact ⟨before, t, path, atRet, step, target, restored, eq.symm ▸ header, eq.symm ▸ preserve⟩

end BtcLean.Impl.ISA.RV64.StackCopy
