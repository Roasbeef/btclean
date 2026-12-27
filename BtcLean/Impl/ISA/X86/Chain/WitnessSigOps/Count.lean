import BtcLean.Impl.ISA.X86.Chain.SeenSigOps
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Build

/-!
# The count of the witness script on x86-64

`WitnessSigOps` counts the signature operations of the script on its stack and
releases the block of the script.

Checked claims:

* `itemCount`: from the count to the end of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (SeenAt Since TempScript changes_copy changes_frozen keeps_copy
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {f g : Flags} {b s d : Word} {program item : List UInt8} {witness : List (List UInt8)}
  {v c n : Nat} {m heap : Memory}

/-- The low half of a count. -/
theorem half_count (n : Nat) : zx (word n) = BitVec.ofNat 64 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [zx, word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The count of the item. -/
theorem itemCount (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : ItemSite p H r v program b c witness m) (few : item.length < 2 ^ 30)
    (at_ : ItemPlaced p H fs r item m s d u heap)
    (script : TempScript (user p) H (r 4 - 72#64) item d heap) :
    Leads p lib ⟨coreAMD64WitnessSigOpsBase + 200#64, u, g, heap, fs⟩
      (ItemBack H r f fs (sigOpCount true item) item.length m) := by
  have away := at_.away site.taken
  obtain ⟨u4, df, u7, kept, frame, since, text, place⟩ := at_
  have more : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have link := site.link
  have stack := site.stack
  have top := site.top
  have taken := site.taken
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := frame.code .witnessSigOps
  have seen : SeenAt (user p) (r 4 - 264#64, 176) (r 4 - 72#64) item heap := by
    have object : Owned (reads p) (writes p) 8 (r 4 - 72#64, 32) := by region
    refine script.seen object (by omega) (by region) fun long => ?_
    rcases place.place with ⟨le, _⟩ | ⟨_, _, _, _, fresh⟩
    · omega
    · exact ((fresh.apart (a := r 4 - 4200#64) (n := 4208) taken).mono_right (by region)).symm
  have callees := frame.callees
  x_run code'
  x_call (leads_countSeen (accurate := true) (bytes := item) host (script := by
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551520#64 - 168#64 = r 4 - 264#64 by bv_omega]
    have stack : Owned (reads p) (writes p) 8 (r 4 - 264#64, 176) := by region
    exact (seen.after (T := [(r 4 - 96#64, 8)]) (by region) stack.write
      (by simpa using by region)).less (by region))) with q out changes result
  rw [show r 4 + 18446744073709551352#64 = r 4 - 264#64 by bv_omega] at changes
  replace changes : Changes [(r 4 - 264#64, 176)] heap out := by region
  have part : Part (r 4 - 264#64, 176) (r 4 - 4200#64, 4200) := by region
  have still := changes_frozen (p := user p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes
    (by simpa using taken_part (since.owned taken) (part.trans more))
  have frame := frame.copied host still (changes_copy changes (by simpa using by region))
  have since := since.trans step (by simp) (by simpa using .inl part)
  have object := changes_copy changes (a := r 4 - 72#64) (n := 32) (by simpa using by region)
  have size : readLE out (r 4 - 44#64) 4 =
      BitVec.ofNat 64 (if item.length ≤ 28 then item.length else item.length + 29) := by
    have := script.size
    x_fact
  have place := place.after step fun _ => by x_fact
  clear changes script object step
  have code' := frame.code .witnessSigOps
  rw [half_count] at result
  rcases place.place with ⟨le, rfl⟩ | ⟨long, valid, ptr, live, fresh⟩
  · rw [ite_eq_left le] at size
    x_run code' 250
    rw [narrow_ofNat, narrow_ofNat, toNat_small32 (by omega),
      wide_small (Nat.mod_lt _ (by decide))]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    exact itemEnd host link stack top frame (since.less (by omega)) (by x_fact) (by x_fact)
      (by x_keeps) (by x_fact)
  · rw [ite_eq_right (by omega)] at size
    x_run code' 250
    rw [narrow_ofNat, narrow_ofNat, toNat_small32 (by omega),
      wide_small (Nat.mod_lt _ (by decide))]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 250
    refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 24)] out mid ∧
      readLE mid (r 4 - 96#64) 8 = 8552330#64 ∧ readLE mid (r 4 - 80#64) 8 =
        BitVec.ofNat 64 (sigOpCount true item % 2 ^ 32)) ⟨by region, by x_fact, by x_fact⟩ ?_
    rintro mid ⟨stores, ret, spill⟩
    have part : Part (r 4 - 96#64, 24) (r 4 - 4200#64, 4200) := by region
    have step := Since.changes (H := H) stores
      (by simpa using taken_part (since.owned taken) (part.trans more))
    have frame := frame.copied host (changes_frozen (p := user p) stores (by simpa using by region))
      (changes_copy stores (by simpa using by region))
    have since := since.trans step (by simp) (by simpa using .inl part)
    have live := step.blocks _ _ (by omega) valid live (by simp)
    clear stores step
    have code := frame.code
    x_heap (leads_free (H := H) (n := item.length) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by bv_omega] at release
    have low : Part (r 4 - 4192#64, 4096) (r 4 - 4200#64, 4200) := by region
    have gone := Since.release release
    have offSpill : Apart (d, item.length) (r 4 - 80#64, 8) :=
      (fresh.apart (a := r 4 - 4200#64) (n := 4208) taken).mono_right (by region)
    have held := keeps_copy gone.keeps (a := r 4 - 80#64) (n := 8)
      (taken_part (since.owned taken) (by region)) (by simpa using ⟨offSpill, by region⟩)
    have frame := frame.copied host same (keeps_copy gone.keeps
      (taken_part (since.owned taken) (by region)) (by simpa using ⟨away, by region⟩))
    have since := since.trans gone
      (by simpa using ⟨by omega, fresh⟩) (by simpa using .inl low)
    have code' := frame.code .witnessSigOps
    x_run code' 250
    exact itemEnd host link stack top frame (since.less (by omega)) (by x_fact) (by x_fact)
      (by x_keeps) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
