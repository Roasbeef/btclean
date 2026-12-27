import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Count
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Round
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Start

/-!
# The end of Core's count for a redeem script on x86-64

Checked claims:

* `redeemEnd`: the function returns the block of its vector and then the count.
* `redeemFail`: a script with something other than pushes has the count 0.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word changes_copy changes_frozen keeps_copy
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {spent n : Nat} {lock sig : List UInt8} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function without its vector. -/
theorem redeemReturn (host : Host p lib fs) (site : RedeemSite p H r lock sig m)
    (frame : ItemFrame p fs r m heap) (since : Since H [] [(r 4 - 4328#64, 4328)] spent m heap)
    (few : spent ≤ 2 * sig.length) (count : n = payToScriptHashSigOpCount lock sig)
    (u4 : u 4 = r 4 - 120#64) (df : Forward u) (u5 : u 5 = zx (word n))
    (kept : Keeps [13, 14, 15] u r) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 380#64, u, g, heap, fs⟩
      (RedeemBack H r f fs lock sig m) := by
  have ⟨link, _, stack, top, _, _, _, _, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, callees, back, s12, s5, s3, sg⟩ := frame
  have code' := code .redeemSigOpCount
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) since.keeps
    ⟨since.less few, ?_⟩
  rw [← count]
  x_fact

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem redeemEnd (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) (few : spent ≤ 2 * sig.length)
    (count : n = payToScriptHashSigOpCount lock sig) {t : State}
    (now : RedeemCounted p H fs r m spent n t) :
    Leads p lib t (RedeemBack H r f fs lock sig m) := by
  obtain ⟨_, u, g, heap, _⟩ := t
  obtain ⟨rfl, rfl, u4, df, u5, kept, frame, data, b, c, u3, held⟩ := now
  dsimp only at u4 df u5 kept frame u3 held
  have ⟨link, _, stack, top, taken, _, _, _, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have more : Part (r 4 - 4328#64, 4328) (r 4 - 4328#64, 4336) := .head (by decide)
  have mine := taken_part taken more
  have edge := held.vector.edge
  have code' := frame.code .redeemSigOpCount
  x_run code' 380
  refine leads_branch (fun null => ?_) fun some => ?_
  · exact redeemReturn host site frame held.since few count (by x_fact) (by x_fact) (by x_fact)
      (by x_keeps)
  · x_run code' 380
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun mid => Changes [(r 4 - 128#64, 8)] heap mid ∧
      readLE mid (r 4 - 128#64) 8 = 8614684#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have slot : Owned (reads p) (writes p) 8 (r 4 - 128#64, 8) := by region
    have part : Part (r 4 - 128#64, 8) (r 4 - 4328#64, 4328) := by region
    have still := changes_frozen (p := user p) stores (by simpa using slot.write)
    have frame := frame.copied host still (changes_copy stores (by simpa using by region))
    have held := held.after (Since.changes stores
      (by simpa using taken_part (held.since.owned mine) part)) still mine (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    clear stores still
    obtain ⟨_, zero⟩ | ⟨pos, nonzero, live⟩ := held.vector.live
    · exact absurd zero some
    have limit : c < 2 ^ 64 := held.vector.small.trans_lt (by decide)
    have code := frame.code
    x_heap (leads_delete (H := H) (n := c) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547392#64 = r 4 - 4224#64 by bv_omega] at release
    have low : Part (r 4 - 4224#64, 4096) (r 4 - 4328#64, 4328) := by region
    have gone := Since.release release
    have offFrame : Apart (b, c) (r 4 - 32#64, 40) := (held.away taken).mono_right (by region)
    have frame := frame.copied host same (keeps_copy gone.keeps
      (taken_part (held.since.owned taken) (by region)) (by simpa using ⟨offFrame, by region⟩))
    have since := held.since.trans gone (by simpa using ⟨pos, held.fresh⟩)
      (by simpa using .inl low)
    exact redeemReturn host site frame since (by omega) count (by x_fact) (by x_fact) (by x_fact)
      (by x_keeps)

set_option maxRecDepth 65536 in
/-- A script with something other than pushes has the count 0. -/
theorem redeemFail (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) (hash : isPayToScriptHash lock = true) {t : State}
    (now : RedeemFailed p H fs r sig m t) : Leads p lib t (RedeemBack H r f fs lock sig m) := by
  obtain ⟨_, u, g, heap, _⟩ := t
  obtain ⟨rfl, rfl, u4, df, kept, frame, none, spent, data, b, c, few, held⟩ := now
  dsimp only at u4 df kept frame held
  have stack := site.stack
  have first := held.vector.first
  have code' := frame.code .redeemSigOpCount
  x_run code' 359
  refine redeemEnd (n := 0) (spent := spent) host cover site (by omega) ?_ ⟨rfl, rfl, by x_fact,
    by x_fact, by x_fact; rfl, by dsimp only; x_keeps, frame, _, _, _, by x_fact, held⟩
  rw [payToScriptHashSigOpCount, ite_eq_left hash, none]

end BtcLean.Impl.ISA.X86.Chain
