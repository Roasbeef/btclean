import BtcLean.Impl.ISA.X86.CoreShortHash.Program

/-!
  # A fresh SHA-1 or RIPEMD-160 object in Core on x86-64

  The constructor stores the five initial words and a zero count.

  Checked claims:
  * `leads_construct`: afterwards the object holds the empty message. The
    function writes only to the object and to its frame.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Holds holds_initial)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

private theorem two_words (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 ∧
      (readLE m (a + 4#64) 4).truncate 32 = ((readLE m a 8) >>> 32).truncate 32 := by
  have next (i j : Nat) :
      a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [readLE, next]
  constructor <;> bv_decide

/-- The stores make the initial state. -/
private theorem starting {h : ShortHash} {a : Word} (w0 : readLE m a 8 = 0xefcdab8967452301#64)
    (w8 : readLE m (a + 8#64) 8 = 0x1032547698badcfe#64)
    (w16 : readLE m (a + 16#64) 4 = 0xc3d2e1f0#64)
    (count : readLE m (a + 88#64) 8 = 0#64) : Holds h m a [] := by
  have h0 := two_words m a
  have h8 := two_words m (a + 8#64)
  rw [w0] at h0
  rw [w8] at h8
  simp only [BitVec.add_assoc] at h8
  refine holds_initial (fun i lt => ?_) count
  cases h <;>
  · interval_cases i
    · exact (congrArg (fun x => BitVec.truncate 32 (readLE m x 4))
        (BitVec.add_zero a)).trans h0.1
    · exact h0.2
    · exact h8.1
    · exact h8.2
    · exact congrArg (BitVec.truncate 32) w16

set_option maxRecDepth 65536 in
/-- The constructor makes an object for the empty message. -/
theorem leads_construct (h : ShortHash) (prog : Program h p fs m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 96)) (gap : Apart (r 4 - 24#64, 32) (r 7, 96)) :
    Leads p lib ⟨Service.construct.base h, r, f, m, fs⟩
      (Returned saved ⟨Service.construct.base h, r, f, m, fs⟩ [(r 7, 96), (r 4 - 24#64, 24)]
        fun _ heap => Holds h heap (r 7) []) := by
  have code := prog.methods .construct
  obtain ⟨initial, initialFixed, i0, i8, guard, guardFixed⟩ :=
    (⟨prog.initial, prog.initialFixed, prog.initial0, prog.initial8, prog.guard,
      prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  cases h <;>
  · simp only [image, Service.base] at code ⊢
    x_run code
    x_run code
    x_return
    exact starting (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]; rfl) (by simp only [readMemory])

end BtcLean.Impl.ISA.X86.CoreShortHash
