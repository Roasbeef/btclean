import BtcLean.Impl.ISA.Core.CompactPieces
import BtcLean.Impl.ISA.X86.CoreSha256.Write

/-!
  # Core's WriteCompactSize for the hash writer on x86-64

  A length takes one, three, five or nine bytes. The function writes a marker
  and then the length.

  Checked claims:
  * `leads_count`: afterwards the object took in the encoding of the length.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha
open BtcLean.Serialize
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

private theorem again {n : Nat} (x : BitVec n) (le : n ≤ 64) :
    ((x.setWidth 64).setWidth n).setWidth 64 = x.setWidth 64 := by
  rw [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]

private theorem four_bytes {x : Word} (h : x >>> 32 = 0#64) : x.toNat < 4294967296 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this
  omega

private theorem eight_bytes {x : Word} (h : x >>> 32 ≠ 0#64) : 4294967296 ≤ x.toNat := by
  by_contra less
  refine h (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- `WriteCompactSize` writes the length in RSI to the object at RDI. -/
theorem leads_count (prog : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1160#64, 1160)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 104))
    (one : Apart (r 4 - 1160#64, 1168) (r 7, 104)) :
    Leads p lib ⟨coreAMD64WriteCompactSizeBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64WriteCompactSizeBase, r, f, m, fs⟩
        [(r 7, 104), (r 4 - 1160#64, 1160)] fun _ heap =>
          Taken m heap (r 7) (CompactSize.encode (UInt64.ofBitVec (r 6)))) := by
  have code := prog.methods .count
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  have since {heap : Memory} (c : Changes [(r 4 - 1160#64, 1160)] m heap) :
      Taken m heap (r 7) [] := (Taken.none m (r 7)).elsewhere c (by region)
  x_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code
    x_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    x_run code
    x_run code
    x_return
    refine cast (congrArg (Taken m _ (r 7)) ?_) ((since ?_).trans one_)
    · exact compact_one h (by
        simp only [readMemory, BitVec.ushiftRight_zero, again _ (Nat.le_add_right 8 56)])
    · region
  x_run code
  refine leads_branch (fun mid => ?_) fun mid => ?_
  · x_run code
    x_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    x_run code
    x_call leads_write (n := 2) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
    x_run code
    x_run code
    x_return
    refine cast (congrArg (Taken m _ (r 7)) ?_)
      ((((since ?_).trans one_).elsewhere (qs := [(r 4 - 1160#64, 1160)]) ?_ ?_).trans two_)
    · refine compact_two (by omega) (by omega) ?_ ?_ <;>
        simp only [readMemory, BitVec.ushiftRight_zero]
      · rfl
      · exact again _ (by decide)
    all_goals region
  x_run code
  refine leads_branch (fun high => ?_) fun high => ?_
  · have high := eight_bytes (by simpa using high)
    x_run code
    x_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    x_run code
    x_call leads_write (n := 8) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
    x_run code
    x_run code
    x_return
    refine cast (congrArg (Taken m _ (r 7)) ?_)
      ((((since ?_).trans one_).elsewhere (qs := [(r 4 - 1160#64, 1160)]) ?_ ?_).trans two_)
    · refine compact_eight high ?_ ?_ <;> simp only [readMemory, BitVec.ushiftRight_zero]
      rfl
    all_goals region
  · have high := four_bytes (by simpa using high)
    x_run code
    x_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    x_run code
    x_call leads_write (n := 4) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
    x_run code
    x_run code
    x_return
    refine cast (congrArg (Taken m _ (r 7)) ?_)
      ((((since ?_).trans one_).elsewhere (qs := [(r 4 - 1160#64, 1160)]) ?_ ?_).trans two_)
    · refine compact_four (by omega) high ?_ ?_ <;>
        simp only [readMemory, BitVec.ushiftRight_zero]
      · rfl
      · exact again _ (by decide)
    all_goals region

end BtcLean.Impl.ISA.X86.CoreSha256
