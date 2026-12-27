import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Count
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Round
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Start

/-!
# The end of the redeem script count

`CScript::GetSigOpCount(const CScript&)` returns the block of its local vector
and restores the registers of its caller.

Checked claims:

* `redeemEnd`: the function returns the count that it has.
* `redeemFail`: it returns 0 when the script that spends has something other
  than pushes.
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
  {b cell d s : Word} {c spent : Nat} {lock sig data : List UInt8} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function without its vector. -/
theorem redeemReturn {n : Nat} (site : RedeemSite p H r lock sig m)
    (saved : RedeemSaved p lib cell r heap)
    (since : Since H [] [(r 2 - 4368#64, 4368)] spent m heap)
    (few : spent ≤ 2 * sig.length) (count : n = payToScriptHashSigOpCount lock sig)
    (u2 : u 2 = r 2 - 160#64) (u8 : u 8 = sx (word n)) (u22 : u 22 = cell)
    (kept : Keeps [3, 4, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 266#64, u, heap⟩ (RedeemBack H r lock sig m) := by
  obtain ⟨link, stack, high, taken, lockAt, sigAt, small, room⟩ := site
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  have code' := saved.code .redeemSigOpCount
  obtain ⟨_, _, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := id saved
  rv_run code'
  rv_run code'
  refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) since.keeps ⟨since.less few, ?_⟩
  rw [← count]
  rv_fact

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem redeemEnd {n : Nat} (cover : lib.Covers (heapLibrary H))
    (site : RedeemSite p H r lock sig m) (few : spent ≤ 2 * sig.length)
    (count : n = payToScriptHashSigOpCount lock sig) {t : State}
    (now : RedeemCounted p lib H cell r m spent n t) :
    Leads p lib t (RedeemBack H r lock sig m) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u2, u8, u22, kept, saved, data, b, c, u9, held⟩ := now
  dsimp only at at_ u2 u8 u22 kept saved u9 held
  subst at_
  have taken := site.taken
  have stack := site.stack
  have first := held.vector.first
  have edge := held.vector.edge
  have code' := saved.code .redeemSigOpCount
  rv_run code' 266
  refine leads_branch (fun null => ?_) fun some => ?_
  · exact redeemReturn site saved held.since few count (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps)
  · rv_run code' 266
    rw [add_sub_cancel_word]
    obtain ⟨_, zero⟩ | ⟨pos, nonzero, live⟩ := held.vector.live
    · exact absurd zero some
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have large := held.vector.small
    have limit : c < 2 ^ 64 := large.trans_lt (by decide)
    rv_heap (leads_delete (n := c) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 160#64 - 4096#64, 4096)] heap fin b c := by assumption
    rw [show r 2 - 160#64 - 4096#64 = r 2 - 4256#64 by rw [BitVec.sub_sub]; rfl] at release
    have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
    have low : Part (r 2 - 4256#64, 4096) (r 2 - 4368#64, 4368) := by region
    have gone := Since.release release
    have offFrame : Apart (b, c) (r 2 - 88#64, 88) := (held.away taken).mono_right (by region)
    have saved := saved.copied (by assumption) (keeps_copy gone.keeps
      (taken_part mine (by region)) (by simpa using ⟨offFrame, by region⟩))
    have since := held.since.trans gone (by simpa using ⟨pos, held.fresh⟩)
      (by simpa using .inl low)
    exact redeemReturn site saved since (by omega) count (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps)

set_option maxRecDepth 65536 in
/-- A script with something other than pushes has the count 0. -/
theorem redeemFail (cover : lib.Covers (heapLibrary H)) (site : RedeemSite p H r lock sig m)
    (hash : isPayToScriptHash lock = true) {t : State}
    (now : RedeemFailed p lib H cell r sig m t) : Leads p lib t (RedeemBack H r lock sig m) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u2, u22, kept, saved, none, spent, data, b, c, few, held⟩ := now
  dsimp only at at_ u2 u22 kept saved held
  subst at_
  have stack := site.stack
  have first := held.vector.first
  have code' := saved.code .redeemSigOpCount
  rv_run code' 250
  refine redeemEnd (n := 0) (spent := spent) cover site (by omega) ?_ ⟨rfl, by rv_fact, rfl,
    by rv_fact, by dsimp only; rv_keeps, saved, _, _, _, by rv_fact, held⟩
  rw [payToScriptHashSigOpCount, ite_eq_left hash, none]

end BtcLean.Impl.ISA.RV64.Chain
