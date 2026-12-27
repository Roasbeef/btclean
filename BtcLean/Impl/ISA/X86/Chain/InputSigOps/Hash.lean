import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Direct
import BtcLean.Impl.ISA.X86.Chain.PayToScriptHash
import BtcLean.Impl.ISA.X86.Chain.PushOnly

/-!
# The script hash test of Core's witness count for an input on x86-64

A script hash output may hide a witness program. `CountWitnessSigOps` looks for it
only when the script of the input is a sequence of pushes.

Checked claims:

* `inputHash`: the function has counted nothing, or the output is a script hash
  and the input only has pushes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector SeenAt Since changes_copy changes_frozen taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (isPayToScriptHash isPushOnly)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r : Nat → Word} {sig lock : List UInt8} {witness : List (List UInt8)} {flags : Script.Flags}
  {m : Memory}

/-- The function looks at the last push of the script of the input. -/
def InputPushes (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (m : Memory) : State → Prop :=
  Reached (coreAMD64CountWitnessSigOpsBase + 332#64) fs fun u heap => InputRegs r u ∧
    u 13 = r 7 ∧ InputSaved p fs r m heap ∧
      HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m 0 [] 0#64 0 heap

set_option maxRecDepth 65536 in
/-- The test for a script hash and a script of pushes. -/
theorem inputHash (host : Host p lib fs) (site : InputSite p H r flags sig lock s witness m)
    {t : State} (now : InputOther p H fs r lock s m t) :
    Leads p lib t fun t => (¬(isPayToScriptHash lock = true ∧ isPushOnly sig = true) ∧
      InputCounted p H fs r m 0 0 t) ∨
      isPayToScriptHash lock = true ∧ isPushOnly sig = true ∧ InputPushes p H fs r m t := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, ⟨u4, u3, u5, u14, df⟩, u12, u13, saved, held, lockAt⟩ := now
  dsimp only at at_ tls u4 u3 u5 u14 df u12 u13 saved held lockAt
  subst at_
  obtain rfl := tls.symm
  have stack := site.stack
  have taken := site.taken
  have offLock := site.offLock
  have offText := site.offText
  have sigSmall := site.sigSmall
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have low : Part (r 4 - 168#64, 24) (r 4 - 184#64, 184) := by region
  have nothing {q : Nat → Word} {g : Flags} {out : Memory} (saved : InputSaved p fs r m out)
      (held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m 0 [] 0#64 0 out)
      (q4 : q 4 = r 4 - 184#64) (df : Forward q)
      (no : ¬(isPayToScriptHash lock = true ∧ isPushOnly sig = true)) :
      Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 236#64, q, g, out, fs⟩ fun t =>
        (¬(isPayToScriptHash lock = true ∧ isPushOnly sig = true) ∧ InputCounted p H fs r m 0 0 t) ∨
          isPayToScriptHash lock = true ∧ isPushOnly sig = true ∧ InputPushes p H fs r m t := by
    have code' := saved.code .countWitnessSigOps
    x_run code' 159
    exact .done (.inl ⟨no, rfl, rfl, by x_fact, by x_fact, by x_fact; rfl, saved, _, _, _, held⟩)
  have code' := saved.code .countWitnessSigOps
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
    readLE mid (r 4 - 192#64) 8 = 8555176#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have seen : SeenAt (user p) (r 4 - 216#64, 32) (r 6) lock heap :=
    lockAt.seen (offLock.mono (by region)) (offText.mono (by region))
  have zone : Owned (reads p) (writes p) 8 (r 4 - 216#64, 32) := by region
  have seen : SeenAt (user p) (r 4 - 216#64, 24) (r 6) lock mid :=
    (seen.after stores zone.write (by simpa using by region)).less (by region)
  obtain ⟨saved, held⟩ := input_below host stack mine low saved held stores (by region)
  clear stores lockAt
  have code := saved.code
  x_call (leads_isPayToScriptHash (bytes := lock) host (script := by
    simp only [↓readPut]
    rwa [show r 4 + 18446744073709551424#64 - 24#64 = r 4 - 216#64 by bv_omega])) with
      q out changes result
  rw [show r 4 + 18446744073709551400#64 = r 4 - 216#64 by bv_omega] at changes
  obtain ⟨saved, held⟩ := input_below host stack mine low saved held changes (by region)
  clear changes seen ret
  have q4 : q 4 = r 4 - 184#64 := by x_fact
  have q3 : q 3 = r 2 := by x_fact
  have q5 : q 5 = r 4 - 168#64 := by x_fact
  have q13 : q 13 = r 7 := by x_fact
  have q14 : q 14 = r 4 - 184#64 := by x_fact
  have code' := saved.code .countWitnessSigOps
  x_run code' 236
  rw [result]
  by_cases found : isPayToScriptHash lock = true
  · rw [ite_eq_left found]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    clear result
    x_run code'
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] out mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555272#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    obtain ⟨saved, held⟩ := input_below host stack mine low saved held stores (by region)
    clear stores
    have code := saved.code
    have callees := saved.callees
    have script := site.sigAt.frozen held.same
    x_call (leads_isPushOnly (bytes := sig) host) with w fin changes result
    rw [show r 4 + 18446744073709551272#64 = r 4 - 344#64 by bv_omega] at changes
    obtain ⟨saved, held⟩ := input_below host stack mine low saved held changes (by region)
    clear changes script ret
    have code' := saved.code .countWitnessSigOps
    have w4 : w 4 = r 4 - 184#64 := by x_fact
    have w3 : w 3 = r 2 := by x_fact
    have w5 : w 5 = r 4 - 168#64 := by x_fact
    have w13 : w 13 = r 7 := by x_fact
    have w14 : w 14 = r 4 - 184#64 := by x_fact
    x_run code' 236 332
    by_cases pushes : isPushOnly sig = true
    · rw [ite_eq_left pushes]
      refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
      exact .done (.inr ⟨found, pushes, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact⟩, by x_fact, saved, held⟩)
    · rw [ite_eq_right pushes]
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      exact nothing saved held (by x_fact) (by x_fact) fun h => pushes h.2
  · rw [ite_eq_right found]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    exact nothing saved held (by x_fact) (by x_fact) fun h => found h.1

end BtcLean.Impl.ISA.X86.Chain
