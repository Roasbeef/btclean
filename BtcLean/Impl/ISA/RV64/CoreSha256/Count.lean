import BtcLean.Impl.ISA.RV64.CoreSha256.Write
import BtcLean.Impl.ISA.Core.CompactPieces

/-!
  # Core's WriteCompactSize on RV64

  The function writes a length to a hash object. It passes the marker and the
  payload to `Write` from its own frame.

  Checked claims:
  * `leads_count`: afterwards the object took in the CompactSize encoding of
    the length.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Sha
open BtcLean.Serialize
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- `WriteCompactSize` writes the length in A1 to the object at A0. -/
theorem leads_count (prog : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1168#64, 1168))
    (ctx : Owned p.readable p.writable 8 (r 10, 104))
    (one : Apart (r 2 - 1168#64, 1168) (r 10, 104)) :
    Leads p lib ⟨coreRV64WriteCompactSizeBase, r, m⟩
      (Returned ⟨coreRV64WriteCompactSizeBase, r, m⟩ [(r 10, 104), (r 2 - 1168#64, 1168)]
        fun _ heap =>
          Taken m heap (r 10) (CompactSize.encode (UInt64.ofBitVec (r 11)))) := by
  have code := prog.methods .count
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have since {heap : Memory} (c : Changes [(r 2 - 1168#64, 1168)] m heap) :
      Taken m heap (r 10) [] := (Taken.none m (r 10)).elsewhere c (by region)
  rv_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code
    rv_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    rv_run code
    rv_run code
    rv_return
    refine cast (congrArg (Taken m _ (r 10)) ?_) ((since ?_).trans one_)
    · exact compact_one h (by simp only [readMemory, BitVec.ushiftRight_zero])
    · region
  rv_run code
  refine leads_branch (fun mid => ?_) fun mid => ?_
  · rv_run code
    rv_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    rv_run code
    rv_call leads_write (n := 2) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
    rv_run code
    rv_run code
    rv_return
    refine cast (congrArg (Taken m _ (r 10)) ?_)
      ((((since ?_).trans one_).elsewhere (qs := [(r 2 - 1168#64, 1168)]) ?_ ?_).trans two_)
    · refine compact_two (by omega) mid ?_ ?_ <;>
        simp only [readMemory, BitVec.ushiftRight_zero]
      rfl
    all_goals region
  rv_run code
  have most : (18446744073709551615#64 >>> 32).toNat = 4294967295 := rfl
  refine leads_branch (fun high => ?_) fun high => ?_
  · rv_run code
    rv_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    rv_run code
    rv_call leads_write (n := 8) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
    rv_run code
    rv_run code
    rv_return
    refine cast (congrArg (Taken m _ (r 10)) ?_)
      ((((since ?_).trans one_).elsewhere (qs := [(r 2 - 1168#64, 1168)]) ?_ ?_).trans two_)
    · refine compact_eight (by omega) ?_ ?_ <;>
        simp only [readMemory, BitVec.ushiftRight_zero]
      rfl
    all_goals region
  · rv_run code
    rv_call leads_write (n := 1) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
    rv_run code
    rv_call leads_write (n := 4) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
    rv_run code
    rv_run code
    rv_return
    refine cast (congrArg (Taken m _ (r 10)) ?_)
      ((((since ?_).trans one_).elsewhere (qs := [(r 2 - 1168#64, 1168)]) ?_ ?_).trans two_)
    · refine compact_four (by omega) (by omega) ?_ ?_ <;>
        simp only [readMemory, BitVec.ushiftRight_zero]
      rfl
    all_goals region

end BtcLean.Impl.ISA.RV64.CoreSha256
