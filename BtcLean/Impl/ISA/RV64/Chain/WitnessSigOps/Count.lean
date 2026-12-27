import BtcLean.Impl.ISA.RV64.Chain.SeenSigOps
import BtcLean.Impl.ISA.RV64.Chain.WitnessSigOps.Build

/-!
# The count of the witness script

`WitnessSigOps` calls the accurate count for the script that it built and returns
the block of that script.

Checked claims:

* `itemCount`: the function returns the count of the item.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d : Word} {program item : List UInt8} {witness : List (List UInt8)} {v c n cost : Nat}
  {m mid heap : Memory}

/-- The low half of a count. -/
theorem low_count (n : Nat) : sx (word n) <<< 32 >>> 32 = BitVec.ofNat 64 (n % 2 ^ 32) := by
  have wide (x : BitVec 32) : x.signExtend 64 <<< 32 >>> 32 = x.setWidth 64 := by
    ext i lt
    by_cases low : i < 32
    · simp [BitVec.getElem_signExtend, low, show 32 + i - 32 = i by omega, show 32 + i < 64 by
      omega]
    · simp only [BitVec.getElem_ushiftRight, BitVec.getElem_setWidth]
      rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  unfold sx word
  rw [BitVec.truncate_eq_setWidth, wide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The count of the item. -/
theorem itemCount {s : Word} (cover : lib.Covers (heapLibrary H))
    (site : ItemSite p H r v program b c witness m) (few : item.length < 2 ^ 30)
    (at_ : ItemPlaced p lib H cell r item m s d u heap)
    (script : TempScript p H (r 2 - 104#64) item d heap) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase + 152#64, u, heap⟩
      (ItemBack H r (sigOpCount true item) item.length m) := by
  obtain ⟨u2, u8, u10, kept, saved, since, text, place⟩ := at_
  obtain ⟨link, stack, taken, -, -, -, -, -, -, -, -⟩ := site
  have host := saved.host
  have callees := saved.callees
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := saved.code .witnessSigOps
  have seen : SeenAt p (r 2 - 112#64 - 240#64, 240) (r 2 - 104#64) item heap := by
    refine script.seen (by region) (by omega) (by region) fun long => ?_
    rcases place.place with ⟨le, _⟩ | ⟨_, _, _, _, fresh⟩
    · omega
    · exact ((fresh.apart (a := r 2 - 4208#64) (n := 4208) taken).mono_right (by region)).symm
  rv_run code'
  rv_call (leads_countSeen (accurate := true) (bytes := item) host) with q out changes result
  rw [show r 2 - 112#64 - 240#64 = r 2 - 352#64 by rw [BitVec.sub_sub]; rfl] at changes
  have part : Part (r 2 - 352#64, 240) (r 2 - 4208#64, 4208) := by region
  have still := changes_frozen (p := p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using taken_part (since.owned taken) part)
  have saved := saved.copied still (changes_copy changes (by simpa using by region))
  have since := since.trans step (by simp) (by simpa using .inl part)
  have object := changes_copy changes (a := r 2 - 104#64) (n := 32) (by simpa using by region)
  have size : readLE out (r 2 - 76#64) 4 =
      BitVec.ofNat 64 (if item.length ≤ 28 then item.length else item.length + 29) := by
    have := script.size
    rv_fact
  have place := place.after step fun _ => by rv_fact
  clear changes script object step
  have code' := saved.code .witnessSigOps
  rcases place.place with ⟨le, rfl⟩ | ⟨long, valid, ptr, live, fresh⟩
  · rw [ite_eq_left le] at size
    rv_run code' 186
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    exact itemEnd link stack saved (since.less (by omega)) (by rv_fact) (by rv_fact)
      (by rv_fact; exact low_count _) (by rv_keeps)
  · rw [ite_eq_right (by omega)] at size
    rv_run code' 186
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 186
    have host := saved.host
    rv_heap (leads_free (n := item.length) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 112#64 - 4096#64, 4096)] out fin d item.length := by
      assumption
    rw [show r 2 - 112#64 - 4096#64 = r 2 - 4208#64 by rw [BitVec.sub_sub]; rfl] at release
    have low : Part (r 2 - 4208#64, 4096) (r 2 - 4208#64, 4208) := by region
    have gone := Since.release release
    have offFrame : Apart (d, item.length) (r 2 - 72#64, 72) :=
      (fresh.apart (a := r 2 - 4208#64) (n := 4208) taken).mono_right (by region)
    have saved := saved.copied (by assumption) (keeps_copy gone.keeps
      (taken_part (since.owned taken) (by region)) (by simpa using ⟨offFrame, by region⟩))
    have since := since.trans gone (by simpa using ⟨by omega, fresh⟩) (by simpa using .inl low)
    have code' := saved.code .witnessSigOps
    rv_run code' 186
    exact itemEnd link stack saved (since.less (by omega)) (by rv_fact) (by rv_fact)
      (by rv_fact; exact low_count _) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
