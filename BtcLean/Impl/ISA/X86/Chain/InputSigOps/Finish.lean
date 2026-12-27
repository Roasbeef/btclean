import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Saved
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The end of Core's witness count for an input on x86-64

`CountWitnessSigOps` returns the count that it has in RBX. Before that it frees
the vector for the program.

Checked claims:

* `inputEnd`: the end of the function gives the count to the caller.
* `inputFree`: the same with a vector in front of it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since add_sub_cancel_word taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {f g : Flags} {sig lock : List UInt8} {witness : List (List UInt8)}
  {flags : Script.Flags} {n cost spent : Nat} {m heap : Memory}

/-- What the function returns: the low half of the count `n`. -/
def InputBack (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (fs : Word) (n cost : Nat)
    (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64CountWitnessSigOpsBase, r, f, m, fs⟩ [(r 4 - 4392#64, 4392)] fun q heap =>
    Since H [] [(r 4 - 4392#64, 4392)] cost m heap ∧ q 0 = BitVec.ofNat 64 (n % 2 ^ 32)

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem inputEnd (host : Host p lib fs) (site : InputSite p H r flags sig lock s witness m)
    (saved : InputSaved p fs r m heap) (since : Since H [] [(r 4 - 4392#64, 4392)] cost m heap)
    (u4 : u 4 = r 4 - 184#64) (df : Forward u) (u3 : u 3 = BitVec.ofNat 64 (n % 2 ^ 32)) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 182#64, u, g, heap, fs⟩
      (InputBack H r f fs n cost m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, callees, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .countWitnessSigOps
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) since.keeps
    ⟨since, by x_fact⟩

/-- The function has the count `n` and the vector for the program. -/
def InputCounted (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (m : Memory) (n spent : Nat) : State → Prop :=
  Reached (coreAMD64CountWitnessSigOpsBase + 159#64) fs fun u heap => u 4 = r 4 - 184#64 ∧
    Forward u ∧ u 3 = BitVec.ofNat 64 (n % 2 ^ 32) ∧ InputSaved p fs r m heap ∧ ∃ data b c,
      HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m spent data b c heap

set_option maxRecDepth 65536 in
/-- The return of the vector for the program. -/
theorem inputFree (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) (few : spent ≤ cost) {t : State}
    (now : InputCounted p H fs r m n spent t) : Leads p lib t (InputBack H r f fs n cost m) := by
  obtain ⟨_, u, g, heap, _⟩ := t
  obtain ⟨rfl, rfl, u4, df, u3, saved, data, b, c, held⟩ := now
  dsimp only at u4 df u3 saved held
  have stack := site.stack
  have taken := site.taken
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have first := held.vector.first
  have edge := held.vector.edge
  have code' := saved.code .countWitnessSigOps
  x_run code' 182
  refine leads_branch (fun null => ?_) fun some => ?_
  · exact inputEnd host site saved (held.since.less few) (by x_fact) (by x_fact) (by x_fact)
  · x_run code' 182
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555126#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    obtain ⟨saved, held⟩ := input_below host stack mine (by region) saved held stores (by region)
    clear stores
    obtain ⟨_, zero⟩ | ⟨pos, nonzero, live⟩ := held.vector.live
    · exact absurd zero some
    have limit : c < 2 ^ 64 := held.vector.small.trans_lt (by decide)
    have code := saved.code
    x_heap (leads_delete (H := H) (n := c) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547328#64 = r 4 - 4288#64 by bv_omega] at release
    have low : Part (r 4 - 4288#64, 4096) (r 4 - 4392#64, 4392) := by region
    have gone := Since.release release
    have saved := saved.gone host same gone (taken_part (held.since.owned taken) (by region))
      (by simpa using ⟨(held.away taken).mono_right (by region), by region⟩)
    have since := held.since.trans gone (by simpa using ⟨pos, held.fresh⟩)
      (by simpa using .inl low)
    exact inputEnd host site saved (since.less (by omega)) (by x_fact) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
