import BtcLean.Impl.ISA.X86.WitnessAcceptCode
import BtcLean.Impl.ISA.X86.WitnessStartEnded

/-!
  # The end of verifyWitnessProgram for a later version on x86-64

  Checked claims:
  * Without the flag for Taproot, and for a version from 2, the function returns nil.
  * For version 1 it asks for the main stack to test the size of its items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data flags mark : Word}
  {depth count cost size n : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The return of nil for a program of version 1 with 32 bytes. -/
theorem nil_unready
    (h : Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word 1592) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 392) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [show readLE s.mem (sp + 384#64) 8 = link from known% h 384 8 link]
  exact ⟨h.get user 376 8 (by decide), h.get user 384 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

/-- For a version from 2 the function does not look at the items. -/
theorem nil_later
    (h : Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word 1953) sp g s) (some' : data ≠ 0)
    (many : 2 ≤ n) (small : n < 2 ^ 63) :
    CheckedArrives p s fun u => Runs link (sp + word 392) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 392 8 vm, field% e 392 8 data, field% e 384 8 (word n)]
  refine ⟨h.get user 392 8 (by decide), e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [field% e 384 8 (word n)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [show (1 : Word) = word 1 from rfl, word_test small 1 (by decide)]
    simpa using (show n ≠ 1 by omega))]
  go_step text run []
  rw [ite_eq_right (by simpa using some')]
  go_step text run [field% e 384 8 (word n)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [show (0 : Word) = word 0 from rfl, word_test small 0 (by decide)]
    simpa using (show n ≠ 0 by omega))]
  go_step text run [show readLE s.mem (sp + 384#64) 8 = link from known% h 384 8 link]
  exact ⟨h.get user 376 8 (by decide), h.get user 384 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

/-- For version 1 it asks for the items. -/
theorem asks_items
    (h : Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size 1))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 1953) sp g s) (some' : data ≠ 0) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64GetStackBase (here + word 2106) sp g s.mem u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 392 8 vm, field% e 392 8 data, field% e 384 8 (word 1)]
  refine ⟨h.get user 392 8 (by decide), e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [field% e 384 8 (word 1)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [field% e 296 8 (word 1)]
  refine ⟨e.get user 296 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessStart
