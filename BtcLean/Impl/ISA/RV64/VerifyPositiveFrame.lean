import BtcLean.Impl.ISA.RV64.VerifyShort
import BtcLean.Impl.ISA.RV64.VerifyPositive

/-!
  # The RV64 verifier frame after either numeric script

  The interpreter changes the main vector header when it pushes a
  number. The verifier still needs the P2SH bit, the unused copy and
  all saved registers and guard after both allocations.

  Checked claims:
  * The actual vector and allocation sizes support sized destruction.
  * The caller's flag, saved stack copy and save area survive the push.
  * The optional error output cannot overlap the new vector allocation.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open Eval.Numeric (Success Effects owned)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory} {s t : State}
  {base eval sp low guard canary buf fresh : Word} {live : Word → Prop} {n : Nat}

/-- The actual allocations and stored header supply all the fields
and permissions needed for destruction with payload size one. -/
theorem positiveElement (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t) :
    OneItem p t.mem sp fresh buf 1 := by
  obtain ⟨_, _, dst, _⟩ := call
  obtain ⟨_, _, _, _, alloc, header, ⟨⟨data, _, endPtr⟩, _⟩, _⟩ := done
  rw [dst] at header
  have aligned := alloc.2.2.1
  exact ⟨singleHeader header, alloc.1.1, alloc.1.2.1, by omega, data, endPtr⟩

/-- The fresh vector does not overlap a protected caller range. -/
theorem positiveApart {a : Word} {k : Nat}
    (alloc : StackMove.Allocation (owned live buf) p fresh) (span : Span live a k) :
    DisjointRead a k fresh 24 :=
  alloc.1.apart (span.mono (fun _ h => Or.inl h))

/-- The verifier's status output stays live across calls and is
separate from the new element, guard and caller frame. -/
theorem positiveSlot {remaining : Word → Prop} (subset : ∀ a, remaining a → live a)
    (env : Environment p m eval sp (r 15) guard canary)
    (liveStatus : r 15 ≠ 0 → Span remaining (r 15) 4)
    (alloc : StackMove.Allocation (owned live buf) p fresh) :
    StatusSlot p remaining sp guard fresh (r 15) := by
  intro nz
  exact ⟨(env.status nz).1, liveStatus nz, (env.status nz).2.1, env.value.2.2.2.2 nz,
    positiveApart alloc ((liveStatus nz).mono subset)⟩

/-- The numeric helper scratch below the interpreter ends before the
outer verifier frame. -/
theorem scratchApart (stack : child sp = low + 144) : DisjointRead low 144 sp 720 := by
  have top : sp = low + 1888#64 := by
    have h := congrArg (fun x : Word => x + 1744) stack
    simpa only [child, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
      using h
  intro i hi
  rw [top, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  change 144 ≤ (1888 + i % 2 ^ 64) % 2 ^ 64
  omega

private theorem vectorGap {k : Word} (fits : k.toNat + 8 ≤ 720)
    (aside : k.toNat + 8 ≤ 56 ∨ 80 ≤ k.toNat) :
    DisjointRead (sp + 56) 24 (sp + k) 8 := by
  apply DisjointRead.atOffsets
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have bound := i.isLt
  change 24 ≤ (2 ^ 64 - 56 + (k.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
  omega

private theorem retainedWord (env : Environment p m eval sp (r 15) guard canary)
    (fields : Fields sp (r 15) regs) (dst : regs 10 = sp + 56)
    (stack : child sp = low + 144) (protectedFrame : Span live sp 720)
    (effects : Effects live regs low (child sp) m heap)
    (k : Word) (fits : k.toNat + 8 ≤ 720)
    (aside : k.toNat + 8 ≤ 56 ∨ (80 ≤ k.toNat ∧ k.toNat + 8 ≤ 104) ∨ 600 ≤ k.toNat) :
    readLE heap (sp + k) 8 = readLE m (sp + k) 8 := by
  apply Eq.trans _ (env.resultWord fields k fits (by omega))
  apply effects
  · simpa using protectedFrame.field k.toNat 8 fits
  · simpa using (scratchApart stack).field k.toNat 8 fits
  · simpa using (child_apart sp).field k.toNat 8 fits
  · rw [dst]
    exact vectorGap fits (by omega)

/-- Any interpreter with the stated external effects preserves the saved P2SH bit,
the empty copy header and the full save area, including the canary. -/
theorem frameAfterCall {link script record : Word}
    (env : Environment p s.mem eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r link script record s)
    (fields : Fields sp (r 15) s.regs)
    (stack : child sp = low + 144) (protectedFrame : Span live sp 720)
    (effects : Effects live s.regs low (child sp) s.mem t.mem)
    (copy : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r) :
    readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
    EmptyCopy t.mem sp ∧ Saved t.mem sp canary r := by
  obtain ⟨_, _, dst, _, _, _, _, data, err, _⟩ := call
  have keep := retainedWord env fields dst stack protectedFrame effects
  refine ⟨keep 8 (by decide) (by decide), ?_, saved.after ?_⟩
  · simpa (disch := decide) only [EmptyCopy, keep] using copy
  · exact fun k lo hi => keep k hi (.inr (.inr lo))

/-- Any interpreter with the stated external effects preserves the saved P2SH bit,
the empty copy header and the full save area, including the canary. -/
theorem frameAfterEval (env : Environment p s.mem eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (protectedFrame : Span live sp 720)
    (effects : Effects live s.regs low (child sp) s.mem t.mem)
    (copy : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r) :
    readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
    EmptyCopy t.mem sp ∧ Saved t.mem sp canary r := by
  have ⟨_, _, _, _, _, _, _, data, err, _⟩ := call
  exact frameAfterCall env call ⟨.inr data, err⟩ stack protectedFrame effects copy saved

/-- The positive interpreter return preserves the saved P2SH bit,
the empty copy header and the full save area, including the canary. -/
theorem positiveFrame (env : Environment p s.mem eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (protectedFrame : Span live sp 720)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (copy : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r) :
    readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
    EmptyCopy t.mem sp ∧ Saved t.mem sp canary r := by
  obtain ⟨_, _, _, _, _, _, _, effects⟩ := done
  exact frameAfterEval env call stack protectedFrame effects copy saved

end BtcLean.Impl.ISA.RV64.Verify
