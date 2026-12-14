import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdInit

/-!
  # RV64 Core returns from the RIPEMD-160 constructor

  The final two stores save the actual link and reset the byte
  count. The guard load selects the ordinary return block.

  Checked claims:
  * The linked code reaches the saved return address, restores
    the stack pointer and preserves the callee-saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

/-- The constructor saves the link below the interpreter frame
and records zero input bytes in the receiver. -/
def finishRipemd (m : Memory) (link : Word) : Memory :=
  store64 (store64 m (child sp + -8) link) (child sp + 1240) 0

/-- The constructor clears the byte count, checks the guard
against the saved copy and returns through the reloaded link. -/
theorem ripemdReturn (mapped : Text.Mapped coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor m)
    (ex : TextAccess permissions coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor.size)
    (top : r 2 = child sp + -32) (receiver : r 10 = child sp + 1152)
    (ptr : r 14 = 0x6028) (link : r 1 = coreRV64EvalScriptBase + 13052)
    (guard : readLE m (child sp + -24) 8 = readLE m 0x6028 8) :
    CheckedArrives permissions ⟨coreRV64Ripemd160CtorBase + 66, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 13052 ∧ t.regs 2 = child sp ∧
      (∀ j, j ∉ [1, 2, 13, 15] → t.regs j = r j) ∧ t.mem = finishRipemd m (r 1)) := by
  iterate 2
    rv_window mapped ex
    refine resumeStore ex (by
      first | rw [top] | rw [receiver]
      exact ⟨by decide, writable (by decide) (by decide)⟩) mapped ?_
    clear mapped
    intro mapped
  rv_window mapped ex
  rw [top, ptr, receiver]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [show storeLE 8 (storeLE 8 m (child sp + -32 + 24) (r 1))
        (child sp + 1152 + 88) 0 = finishRipemd m (r 1) from rfl,
    show child sp + -32 + 8 = child sp + -24 from rfl]
  have saved : readLE (finishRipemd m (r 1)) (child sp + -24) 8 = readLE m (child sp + -24) 8 := by
    simp (disch := decide) only [finishRipemd, store64, DisjointRead.read_field]
  have value : readLE (finishRipemd m (r 1)) 0x6028 8 = readLE m 0x6028 8 := by
    unfold finishRipemd
    rw [DisjointRead.read_store (away (by decide)), DisjointRead.read_store (away (by decide))]
  rw [saved, value, guard, ite_eq_right (by simp)]
  rw [top, receiver] at mapped
  change Text.Mapped _ _ (finishRipemd m (r 1)) at mapped
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  have ra : readLE (finishRipemd m (r 1)) (child sp + -8) 8 = r 1 := by
    rw [finishRipemd, store64, DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readLE_store64]
  rw [show child sp + -32 + 24 = child sp + -8 from rfl, ra, link]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
