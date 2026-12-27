import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Build
import BtcLean.Impl.ISA.X86.Chain.SeenSigOps
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Count

/-!
# The count of the redeem script on x86-64

The function counts the signature operations of the script on its stack and
releases the block of the script.

Checked claims:

* `redeemCount`: from the count to the return of the vector.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector SeenAt Since TempScript changes_copy changes_frozen
  keeps_copy taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {r u : Nat → Word} {g : Flags} {b d : Word} {c spent : Nat} {lock sig data : List UInt8}
  {m heap : Memory}

/-- The function has the count `n`. It still has its local vector. -/
def RedeemCounted (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (m : Memory) (spent n : Nat) : State → Prop :=
  Reached (coreAMD64RedeemSigOpCountBase + 359#64) fs fun u heap =>
    u 4 = r 4 - 120#64 ∧ Forward u ∧ u 5 = zx (word n) ∧ Keeps [13, 14, 15] u r ∧
      ItemFrame p fs r m heap ∧ ∃ data b c, u 3 = b ∧
        HeldVector (user p) H (r 4 - 4328#64, 4328) (r 4 - 104#64) m spent data b c heap

set_option maxRecDepth 65536 in
/-- The count of the last push. -/
theorem redeemCount (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) (short : data.length ≤ sig.length)
    (at_ : RedeemPlaced p H fs r data m spent b c d u heap)
    (script : TempScript (user p) H (r 4 - 72#64) data d heap) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 304#64, u, g, heap, fs⟩
      (RedeemCounted p H fs r m spent (sigOpCount true data)) := by
  obtain ⟨u4, df, u7, u3, kept, frame, push⟩ := at_
  have ⟨link, _, stack, top, taken, _, _, small, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have limit : data.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le (short.trans small)
  have code' := frame.code .redeemSigOpCount
  have away := push.away (x := r 4 - 32#64) (k := 40) (taken_part taken (by region)) (by region)
  have seen : SeenAt (user p) (r 4 - 296#64, 176) (r 4 - 72#64) data heap := by
    have object : Owned (reads p) (writes p) 8 (r 4 - 72#64, 32) := by region
    exact script.seen object (by omega) (by region) fun _ =>
      (push.away (taken_part taken (by region)) (by region)).symm
  have callees := frame.callees
  x_run code'
  x_call (leads_countSeen (accurate := true) (bytes := data) host (script := by
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551488#64 - 168#64 = r 4 - 296#64 by bv_omega]
    have stack : Owned (reads p) (writes p) 8 (r 4 - 296#64, 176) := by region
    exact (seen.after (T := [(r 4 - 128#64, 8)]) (by region) stack.write
      (by simpa using by region)).less (by region))) with q out changes result
  rw [show r 4 + 18446744073709551320#64 = r 4 - 296#64 by bv_omega] at changes
  replace changes : Changes [(r 4 - 296#64, 176)] heap out := by region
  have zone : Owned (reads p) (writes p) 8 (r 4 - 296#64, 176) := by region
  have frame := frame.copied host (changes_frozen (p := user p) changes (by simpa using zone.write))
    (changes_copy changes (by simpa using by region))
  have push := push.after changes (by region) zone.write (by region) (by region) (by region)
  have object := changes_copy changes (a := r 4 - 72#64) (n := 32) (by simpa using by region)
  have size : readLE out (r 4 - 44#64) 4 =
      BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29) := by
    have := script.size
    x_fact
  clear changes script object
  have code' := frame.code .redeemSigOpCount
  rw [half_count] at result
  rcases push.place.place with ⟨le, _⟩ | ⟨long, valid, ptr, live, fresh⟩
  · rw [ite_eq_left le] at size
    x_run code' 359
    rw [narrow_ofNat, narrow_ofNat, toNat_small32 (by omega),
      wide_small (Nat.mod_lt _ (by decide)), ← half_count]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    exact reached ⟨by x_fact, by x_fact, by x_fact, by x_keeps, frame, _, _, _, by x_fact,
      push.held⟩
  · rw [ite_eq_right (by omega)] at size
    x_run code' 359
    rw [narrow_ofNat, narrow_ofNat, toNat_small32 (by omega),
      wide_small (Nat.mod_lt _ (by decide)), ← half_count]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 359
    refine leads_pause (known := fun mid => Changes [(r 4 - 128#64, 8)] out mid ∧
      readLE mid (r 4 - 128#64) 8 = 8614637#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have slot : Owned (reads p) (writes p) 8 (r 4 - 128#64, 8) := by region
    have frame := frame.copied host
      (changes_frozen (p := user p) stores (by simpa using slot.write))
      (changes_copy stores (by simpa using by region))
    have push := push.after stores (by region) slot.write (by region) (by region) (by region)
    clear stores ptr live
    rcases push.place.place with ⟨le, _⟩ | ⟨_, _, ptr, live, _⟩
    · omega
    have code := frame.code
    x_heap (leads_free (H := H) (n := data.length) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547392#64 = r 4 - 4224#64 by bv_omega] at release
    have mine := push.held.since.owned taken
    have low : Part (r 4 - 4224#64, 4096) (r 4 - 4328#64, 4328) := by region
    have more : Part (r 4 - 4328#64, 4328) (r 4 - 4328#64, 4336) := .head (by decide)
    have gone := Since.release release
    have frame := frame.copied host same (keeps_copy gone.keeps
      (taken_part mine (by region)) (by simpa using ⟨away, by region⟩))
    have held := push.held.after gone same (taken_part taken more) (by region)
      (by simpa using ⟨by omega, fresh, push.off⟩) (by simpa using .inl ⟨low, by region⟩)
    have code' := frame.code .redeemSigOpCount
    x_run code' 359
    exact reached ⟨by x_fact, by x_fact, by x_fact, by x_keeps, frame, _, _, _, by x_fact, held⟩

end BtcLean.Impl.ISA.X86.Chain
