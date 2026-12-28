import BtcLean.Impl.ISA.X86.CoreSha256.Program
import Mathlib.Tactic.FinCases

/-!
  # A fresh SHA-256 object in Core on x86-64

  The constructor and `Reset` store the eight initial words and a zero count.

  Checked claims:
  * `leads_construct`, `leads_reset`: afterwards the object represents the
    empty message. The functions write only to the object and to their frame.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (Buffered Initial)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

private theorem two_words (m : Memory) (a : Word) :
    (readLE m a 8).truncate 32 = (readLE m a 4).truncate 32 ∧
      ((readLE m a 8) >>> 32).truncate 32 = (readLE m (a + 4#64) 4).truncate 32 := by
  have next (i j : Nat) :
      a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [readLE, next]
  constructor <;> bv_decide

/-- Four stores of two words each make the initial state. -/
private theorem starting {a : Word} (w0 : readLE m a 8 = 0xbb67ae856a09e667#64)
    (w8 : readLE m (a + 8#64) 8 = 0xa54ff53a3c6ef372#64)
    (w16 : readLE m (a + 16#64) 8 = 0x9b05688c510e527f#64)
    (w24 : readLE m (a + 24#64) 8 = 0x5be0cd191f83d9ab#64)
    (count : readLE m (a + 96#64) 8 = 0#64) : Buffered m a [] := by
  refine Initial.buffered ⟨fun i => ?_, count⟩
  have h0 := two_words m a
  have h8 := two_words m (a + 8#64)
  have h16 := two_words m (a + 16#64)
  have h24 := two_words m (a + 24#64)
  rw [w0] at h0
  rw [w8] at h8
  rw [w16] at h16
  rw [w24] at h24
  simp only [BitVec.add_assoc] at h8 h16 h24
  fin_cases i
  · exact (congrArg (fun x => BitVec.truncate 32 (readLE m x 4)) (BitVec.add_zero a)).trans
      h0.1.symm
  · exact h0.2.symm
  · exact h8.1.symm
  · exact h8.2.symm
  · exact h16.1.symm
  · exact h16.2.symm
  · exact h24.1.symm
  · exact h24.2.symm

set_option maxRecDepth 65536 in
/-- The constructor makes an object for the empty message. -/
theorem leads_construct (prog : Program p fs m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8)) (ctx : Owned (reads p) (writes p) 1 (r 7, 104))
    (gap : Apart (r 4 - 24#64, 32) (r 7, 104)) :
    Leads p lib ⟨coreAMD64Sha256CtorBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64Sha256CtorBase, r, f, m, fs⟩ [(r 7, 104), (r 4 - 24#64, 24)]
        fun _ heap => Buffered heap (r 7) []) := by
  have code := prog.methods .construct
  obtain ⟨initial, initialFixed, i0, i8, i16, i24, guard, guardFixed⟩ :=
    (⟨prog.initial, prog.initialFixed, prog.initial0, prog.initial8, prog.initial16,
      prog.initial24, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  x_run code
  x_run code
  x_return
  exact starting (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (by simp only [readMemory])

set_option maxRecDepth 65536 in
/-- `Reset` makes the object one for the empty message. -/
theorem leads_reset (prog : Program p fs m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8)) (ctx : Owned (reads p) (writes p) 1 (r 7, 104))
    (gap : Apart (r 4 - 24#64, 32) (r 7, 104)) :
    Leads p lib ⟨coreAMD64Sha256ResetBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64Sha256ResetBase, r, f, m, fs⟩ [(r 7, 104), (r 4 - 24#64, 24)]
        fun q heap => q 0 = r 7 ∧ Buffered heap (r 7) []) := by
  have code := prog.methods .reset
  obtain ⟨initial, initialFixed, i0, i8, i16, i24, guard, guardFixed⟩ :=
    (⟨prog.initial, prog.initialFixed, prog.initial0, prog.initial8, prog.initial16,
      prog.initial24, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  x_run code
  x_run code
  x_return
  exact ⟨trivial, starting (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])⟩

end BtcLean.Impl.ISA.X86.CoreSha256
