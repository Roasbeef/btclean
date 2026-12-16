import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactSites

/-!
  # The three return paths of the RV64 CompactSize writer

  Two links land on direct jumps and the third at the guard load.
  The epilogue checks the caller's actual saved canary before it
  restores the link, stack and callee saves.

  Checked claims:
  * All final links resume at the same guard test.
  * With the saved slots intact the helper returns to its actual link.
  * Every preserved register agrees with the caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}

private theorem restore
    (mapped : Text.Mapped coreRV64WriteCompactSizeBase coreRV64WriteCompactSize m)
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (top : q 2 = countFrame nested) (ptr : q 18 = 0x6028) (kept : CountHeld r q)
    (stack : r 2 = countTop nested) (even : r 1 &&& ~~~1 = r 1)
    (saved : CountSaved nested r m) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64WriteCompactSizeBase + 90, q, m⟩ (fun t =>
      t.pc = r 1 ∧ ParserKept r t.regs ∧ t.mem = m) := by
  cases nested <;> (
    obtain ⟨link, s0, s1, s2, canary⟩ := saved
    rv_window mapped ex
    rw [top, ptr, canary, guard]
    refine ⟨access (by decide), access (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    rv_window mapped ex
    rw [top]
    iterate 4 refine ⟨access (by decide), ?_⟩
    rw [link, s0, s1, s2, even]
    refine ⟨_, .refl, rfl, ?_, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rest
    · exact stack.symm
    · exact kept 3 (by decide)
    · exact kept 4 (by decide)
    · rfl
    · rfl
    · rfl
    have eq := kept j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    simp (disch := omega) only [put_apply, ite_eq_right, ite_true, eq])

/-- All three final writes return through the checked guard and restore
the saved link and callee registers without changing memory. -/
theorem compactReturn
    (mapped : Text.Mapped coreRV64WriteCompactSizeBase coreRV64WriteCompactSize s.mem)
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (pc : s.pc = coreRV64WriteCompactSizeBase + 174 ∨
      s.pc = coreRV64WriteCompactSizeBase + 154 ∨ s.pc = coreRV64WriteCompactSizeBase + 90)
    (top : s.regs 2 = countFrame nested) (ptr : s.regs 18 = 0x6028) (kept : CountHeld r s.regs)
    (stack : r 2 = countTop nested) (even : r 1 &&& ~~~1 = r 1)
    (saved : CountSaved nested r s.mem) (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions s (fun t =>
      t.pc = r 1 ∧ ParserKept r t.regs ∧ t.mem = s.mem) := by
  have finish := restore mapped ex top ptr kept stack even saved guard
  rcases s with ⟨pc0, regs, mem⟩
  dsimp only at pc ⊢
  rcases pc with rfl | rfl | rfl
  · rv_window mapped ex
    exact finish
  · rv_window mapped ex
    exact finish
  exact finish

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
