import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.X86.Chain.PayToScriptHash
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.SeenSigOps
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Frame

/-!
# The start of Core's count for a redeem script on x86-64

Checked claims:

* `redeemStart`: the function counts the operations of an output script that is
  not pay-to-script-hash. It otherwise reaches the walk over the script of the
  input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (SeenAt Since changes_copy changes_frozen changes_parts taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r : Nat → Word}
  {f : Flags} {lock sig : List UInt8} {m : Memory}

/-- What the function returns. -/
def RedeemBack (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (fs : Word)
    (lock sig : List UInt8) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64RedeemSigOpCountBase, r, f, m, fs⟩ [(r 4 - 4328#64, 4328)] fun q heap =>
    Since H [] [(r 4 - 4328#64, 4328)] (2 * sig.length) m heap ∧
      q 0 = zx (word (payToScriptHashSigOpCount lock sig))

set_option maxRecDepth 65536 in
/-- The test of the output script. -/
theorem redeemStart (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (site : RedeemSite p H r lock sig m) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase, r, f, m, fs⟩ fun t =>
      RedeemBack H r f fs lock sig m t ∨ isPayToScriptHash lock = true ∧
        Reached (coreAMD64RedeemSigOpCountBase + 47#64) fs (fun u heap =>
          u 4 = r 4 - 120#64 ∧ u 3 = r 6 ∧ Forward u ∧ Keeps [13, 14, 15] u r ∧
            ItemFrame p fs r m heap ∧ Changes [(r 4 - 4328#64, 4328)] m heap) t := by
  obtain ⟨link, df, stack, top, taken, lockAt, sigAt, small, room⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .redeemSigOpCount
  x_run code'
  refine leads_pause (known := fun mid => ItemFrame p fs r m mid ∧
    Changes [(r 4 - 4328#64, 4328)] m mid ∧ readLE mid (r 4 - 128#64) 8 = 8614343#64)
      ⟨?_, by region, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨frame, old, ret⟩
  have code := frame.code
  have lockMid := lockAt.after old stack.write (by simp [Part.refl])
  have lockNow : SeenAt (user p) (r 4 - 152#64, 24) (r 7) lock mid := lockMid.less (by region)
  x_call (leads_isPayToScriptHash (bytes := lock) host (script := by
    simp only [↓readPut]
    rwa [show r 4 + 18446744073709551488#64 - 24#64 = r 4 - 152#64 by bv_omega])) with
    q heap changes result
  rw [show r 4 + 18446744073709551464#64 = r 4 - 152#64 by bv_omega] at changes
  have part : Part (r 4 - 152#64, 24) (r 4 - 4328#64, 4328) := by region
  have same := changes_frozen (p := user p) changes (by simpa using by region)
  have frame := frame.copied host same (changes_copy changes (by simpa using by region))
  have new : Changes [(r 4 - 4328#64, 4328)] m heap :=
    old.trans (changes_parts changes (by simpa using part))
  replace lockMid := lockMid.after changes stack.write (by simpa using part)
  replace new := fun _ : Unit => new
  clear changes old same
  have ⟨code, callees, back, s12, s5, s3, sg⟩ := frame
  have code' := code .redeemSigOpCount
  x_run code' 47
  rw [result]
  by_cases found : isPayToScriptHash lock = true
  · rw [ite_eq_left found]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    refine .done (.inr ⟨found, rfl, rfl, ?_⟩)
    dsimp only
    exact ⟨by x_fact, by x_fact, by x_fact, by x_keeps, frame, new ()⟩
  rw [ite_eq_right found]
  refine leads_branch (fun _ => ?_) fun no => absurd rfl no
  x_run code'
  x_run code'
  have lockNow : SeenAt (user p) (r 4 - 168#64, 168) (r 7) lock heap := lockMid.less (by region)
  refine (leads_countSeen (bytes := lock) (accurate := true) host callees ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
  · x_fact
    exact link
  · x_fact
  · simp only [↓readPut]
    region
  · simp only [↓readPut]
    exact top
  · simpa only [↓readPut] using lockNow
  · x_fact
    rfl
  rintro ⟨pc, q, g, out, seg⟩ ⟨at_, sp, kept, tls, df, changes, result⟩
  simp only [↓readPut] at at_ sp changes
  have all : Changes [(r 4 - 4328#64, 4328)] m out :=
    (new ()).trans (changes_parts changes (by simpa using by region))
  have more : Part (r 4 - 4328#64, 4328) (r 4 - 4328#64, 4336) := .head (by decide)
  have step := (Since.changes (H := H) all (by simpa using taken_part taken more)).less
    (Nat.zero_le (2 * sig.length))
  refine .inl ⟨⟨at_.trans back, sp, ?_, tls, df⟩, step.keeps, step, ?_⟩
  · change Keeps [3, 5, 12, 13, 14, 15] q r
    dsimp only at kept
    x_keeps
  · rw [result, payToScriptHashSigOpCount, ite_eq_right found]

end BtcLean.Impl.ISA.X86.Chain
