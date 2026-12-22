import BtcLean.Impl.ISA.X86.EvalTruncated
import BtcLean.Impl.ISA.X86.VerifyCopyEntry

/-!
  # The x86-64 verifier frame after initial truncation

  The reader's stack lies below the interpreter. The verifier's
  initialized headers, saved registers and guard all lie above
  the interpreter's writes, outside the execution data record.

  Checked claims:
  * The failed interpreter returns both empty stack headers and the saved verifier frame.
  * The original caller's disjoint reads, including its return link, survive the failed call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.Truncated

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m out : Memory} {r : Nat → Word}
  {base eval sp fs canary ret data : Word} {bytes : List UInt8} {s t : State}

/-- A caller read survives both the ordinary verifier footprint
and the additional reader frame below it. -/
def Preserves (sp err : Word) (m out : Memory) : Prop :=
  ∀ a n, DisjointRead (sp - 96) 96 a n → Outside sp err a n → readLE out a n = readLE m a n

private theorem child (sp off : Word) (j : Nat) (hi : off.toNat + j ≤ 2640) :
    DisjointRead (sp - 96) 96 (sp + off) j := by
  rw [BitVec.sub_eq_add_neg]
  apply DisjointRead.atOffsets
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 96 ≤ (2 ^ 64 - (2 ^ 64 - 96) + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
  omega

/-- The actual return address still names the original caller. -/
theorem Preserves.link {err : Word} (h : Preserves sp err m out)
    (incoming : Link p m sp err ret) : Link p out sp err ret :=
  ⟨incoming.1, incoming.2.1,
    (h _ _ (child _ _ _ (by decide)) incoming.2.1).trans incoming.2.2.1, incoming.2.2.2⟩

private theorem slot (status : Status p sp (r 9))
    (entry : EvalCall base sp fs r 324 (r 7) 2176 s)
    (failed : Eval.Truncated.Path p eval sp fs (r 9) (base + 324) data bytes s t)
    (off : Word) (j : Nat) (lo : 1848 ≤ off.toNat) (hi : off.toNat + j ≤ 2632)
    (gap : off.toNat + j ≤ 2176 ∨ 2216 ≤ off.toNat) :
    readLE t.mem (sp + off) j = readLE s.mem (sp + off) j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, record, _⟩ := entry
  apply failed.preserves (child _ _ _ (by omega))
  · intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [record, Eval.Outside, BitVec.add_assoc, BitVec.add_assoc]
  refine ⟨?_, ?_, fun h => by simpa using (status h).2.field off.toNat j hi⟩
  all_goals
    apply DisjointRead.atOffsets
    intro i
    norm_num [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The verifier still owns null vectors and the original save
slots. Every caller location outside the combined writes survives. -/
theorem frame (status : Status p sp (r 9))
    (entry : UnlockingCall base sp fs canary r m s)
    (failed : Eval.Truncated.Path p eval sp fs (r 9) (base + 324) data bytes s t) :
    Saved t.mem sp canary r ∧ Stacks sp t.mem ∧ Preserves sp (r 9) m t.mem := by
  obtain ⟨call, prior, saved, _, empty, _⟩ := entry
  have same := slot status call failed
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [Saved, same]
    exact saved
  · simp (disch := decide) only [Stacks, same]
    exact empty
  intro a n below outside
  obtain ⟨_, _, _, _, _, _, _, _, _, _, record, _⟩ := call
  exact (failed.preserves below (stackPrefix outside.1 (by decide))
    (by rw [record]; exact outside_outputs outside (.inl rfl))).trans (prior a n outside)

end BtcLean.Impl.ISA.X86.Verify.Truncated
