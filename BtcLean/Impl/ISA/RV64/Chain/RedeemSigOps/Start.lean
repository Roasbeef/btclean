import BtcLean.Impl.ISA.RV64.Chain.PayToScriptHash
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Saved
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.SeenSigOps
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Script.SigOps.PayToScriptHash

/-!
# The first test of the redeem script count

`CScript::GetSigOpCount(const CScript&)` counts the operations of a script that
spends a pay-to-script-hash output. For other outputs it jumps to the count of
the output script itself.

Checked claims:

* `redeemStart`: the function returns the count for other outputs, and
  otherwise reaches the walk over the script that spends.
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
  {ptr b cell d s : Word} {c : Nat} {lock sig rest data : List UInt8} {m mid heap : Memory}

/-- What the function returns. -/
def RedeemBack (H : Heap (Data p)) (r : Nat → Word) (lock sig : List UInt8) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreRV64RedeemSigOpCountBase, r, m⟩ [(r 2 - 4368#64, 4368)] fun q heap =>
    Since H [] [(r 2 - 4368#64, 4368)] (2 * sig.length) m heap ∧
      q 10 = sx (word (payToScriptHashSigOpCount lock sig))

set_option maxRecDepth 65536 in
/-- The test of the output script. -/
theorem redeemStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m) (site : RedeemSite p H r lock sig m) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase, r, m⟩ fun t => RedeemBack H r lock sig m t ∨
      isPayToScriptHash lock = true ∧ Reached (coreRV64RedeemSigOpCountBase + 48#64) (fun u heap =>
        u 2 = r 2 - 160#64 ∧ u 8 = r 11 ∧ u 22 = cell ∧ Keeps [3, 4, 24, 25, 26, 27] u r ∧
        RedeemSaved p lib cell r heap ∧ Changes [(r 2 - 4368#64, 4368)] m heap) t := by
  obtain ⟨link, stack, high, taken, lockAt, sigAt, small, room⟩ := site
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .redeemSigOpCount
  rv_run code'
  refine leads_pause (known := fun mid => RedeemSaved p lib cell r mid ∧
    Changes [(r 2 - 4368#64, 4368)] m mid) ⟨?_, by region⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨saved, old⟩
  have host := saved.host
  have code := saved.code
  have callees := saved.callees
  have lockMid := lockAt.after old stack.write (by simp [Part.refl])
  have lockNow : SeenAt p (r 2 + 18446744073709551456#64 - 32#64, 32) (r 10) lock mid :=
    lockMid.less (by region)
  rv_call (leads_isPayToScriptHash (bytes := lock) host) with q heap changes result
  have part : Part (r 2 + 18446744073709551456#64 - 32#64, 32) (r 2 - 4368#64, 4368) := by region
  have same := changes_frozen (p := p) changes (by simpa using by region)
  have saved := saved.copied same (changes_copy changes (by simpa using by region))
  have new : Changes [(r 2 - 4368#64, 4368)] m heap :=
    old.trans (changes_parts changes (by simpa using part))
  replace lockMid := lockMid.after changes stack.write (by simpa using part)
  replace new := fun _ : Unit => new
  clear changes old same
  obtain ⟨host, code, callees, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .redeemSigOpCount
  rv_run code' 48
  by_cases found : isPayToScriptHash lock = true
  · rw [ite_eq_left found]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    refine .done (.inr ⟨found, rfl, ?_⟩)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, saved, new ()⟩ <;> rv_fact
  rw [ite_eq_right found]
  refine leads_branch (fun _ => ?_) fun no => absurd rfl no
  rv_run code'
  rv_run code'
  have lockNow : SeenAt p (r 2 - 240#64, 240) (r 10) lock heap := lockMid.less (by region)
  rv_call (leads_countSeen (bytes := lock) (accurate := true) host) with q out changes result
  have all : Changes [(r 2 - 4368#64, 4368)] m out :=
    (new ()).trans (changes_parts changes (by simpa using by region))
  have step := (Since.changes (H := H) all (by simpa using taken)).less
    (Nat.zero_le (2 * sig.length))
  refine (handed_tail rfl ?_ ?_ step ⟨step, ?_⟩).mono fun _ => .inl
  · rv_fact
  · rv_keeps
  · rw [result, payToScriptHashSigOpCount, ite_eq_right found]

end BtcLean.Impl.ISA.RV64.Chain
