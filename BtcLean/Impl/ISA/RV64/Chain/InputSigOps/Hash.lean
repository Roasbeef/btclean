import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Direct
import BtcLean.Impl.ISA.RV64.Chain.PayToScriptHash
import BtcLean.Impl.ISA.RV64.Chain.PushOnly

/-!
# The script hash test of Core's witness count for an input

A script hash output may hide a witness program. `CountWitnessSigOps` looks for it
only when the script of the input is a sequence of pushes.

Checked claims:

* `inputHash`: the function has counted nothing, or the output is a script hash
  and the input only has pushes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell s : Word} {sig lock : List UInt8} {witness : List (List UInt8)} {flags : Flags}
  {spent : Nat} {m heap : Memory}

/-- The function looks at the last push of the script of the input. -/
def InputPushes (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) : State → Prop :=
  Reached (coreRV64CountWitnessSigOpsBase + 254#64) fun u heap => InputRegs cell r u ∧
    u 19 = r 10 ∧ InputSaved p lib cell r heap ∧
    HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m 0 [] 0#64 0 heap

set_option maxRecDepth 65536 in
/-- The test for a script hash and a script of pushes. -/
theorem inputHash (site : InputSite p lib H r flags sig lock s witness m) {t : State}
    (now : InputOther p lib H cell r lock s m t) :
    Leads p lib t fun t => (¬(isPayToScriptHash lock = true ∧ isPushOnly sig = true) ∧
      InputCounted p lib H cell r m 0 0 t) ∨
      isPayToScriptHash lock = true ∧ isPushOnly sig = true ∧ InputPushes p lib H cell r m t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, ⟨u2, u8, u9, u18, u21, kept⟩, u19, u20, saved, held, lockAt⟩ := now
  dsimp only at at_ u2 u8 u9 u18 u21 kept u19 u20 saved held lockAt
  subst at_
  have stack := site.stack
  have taken := site.taken
  have offLock := site.offLock
  have offText := site.offText
  have sigSmall := site.sigSmall
  have sigAt := site.sigAt.frozen held.same
  have host := saved.host
  have code := saved.code
  have callees := saved.callees
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have seen : SeenAt p (r 2 - 208#64 - 32#64, 32) (r 11) lock heap :=
    lockAt.seen (offLock.mono (by region)) (offText.mono (by region))
  have code' := code .countWitnessSigOps
  rv_run code'
  rv_call (leads_isPayToScriptHash (bytes := lock) host) with q out changes result
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have part : Part (r 2 - 208#64 - 32#64, 32) (r 2 - 4416#64, 4416) := by region
  have still := changes_frozen (p := p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using taken_part mine part)
  have saved := saved.copied still (changes_copy changes (by simpa using by region))
  have held := held.after step still taken (by region) (by simp)
    (by simpa using .inl ⟨part, by region⟩)
  clear changes step still seen lockAt mine
  have code' := saved.code .countWitnessSigOps
  have none {q : Nat → Word} {out : Memory} (saved : InputSaved p lib cell r out) 
      (held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m 0 [] 0#64 0 out)
      (regs : InputRegs cell r q)
      (no : ¬(isPayToScriptHash lock = true ∧ isPushOnly sig = true)) :
      Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 188#64, q, out⟩ fun t =>
        (¬(isPayToScriptHash lock = true ∧ isPushOnly sig = true) ∧
          InputCounted p lib H cell r m 0 0 t) ∨ isPayToScriptHash lock = true ∧
            isPushOnly sig = true ∧ InputPushes p lib H cell r m t := by
    obtain ⟨q2, q8, q9, q18, q21, kept⟩ := regs
    have code' := saved.code .countWitnessSigOps
    rv_run code' 122
    exact .done (.inl ⟨no, rfl, by rv_fact, by rv_fact, by rv_fact; rfl, by dsimp only; rv_keeps,
      saved, _, _, _, held⟩)
  have q2 : q 2 = r 2 - 208#64 := by rv_fact
  have q8 : q 8 = r 2 - 184#64 := by rv_fact
  have q9 : q 9 = r 12 := by rv_fact
  have q18 : q 18 = cell := by rv_fact
  have q19 : q 19 = r 10 := by rv_fact
  have q21 : q 21 = r 2 - 200#64 := by rv_fact
  have kept : Keeps [3, 4, 26, 27] q r := by rv_keeps
  have saved' := fun _ : Unit => saved
  have held' := fun _ : Unit => held
  have limit : sig.length < 2 ^ 30 := sigSmall.trans_lt (by decide)
  rv_run code' 246 188
  by_cases found : isPayToScriptHash lock = true
  · rw [ite_eq_left found]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    clear result
    rv_run code'
    rv_call (leads_isPushOnly host code callees (bytes := sig)) with w fin changes result
    have mine := (held' ()).since.owned (a := r 2 - 4416#64) (n := 4416) taken
    rw [show r 2 - 208#64 - 208#64 = r 2 - 416#64 by rw [BitVec.sub_sub]; rfl] at changes
    have part : Part (r 2 - 416#64, 208) (r 2 - 4416#64, 4416) := by region
    have still := changes_frozen (p := p) changes (by simpa using by region)
    have step := Since.changes (H := H) changes (by simpa using taken_part mine part)
    have saved := (saved' ()).copied still (changes_copy changes (by simpa using by region))
    have held := (held' ()).after step still taken (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    clear changes step still mine
    have code' := saved.code .countWitnessSigOps
    have w2 : w 2 = r 2 - 208#64 := by rv_fact
    have w8 : w 8 = r 2 - 184#64 := by rv_fact
    have w9 : w 9 = r 12 := by rv_fact
    have w18 : w 18 = cell := by rv_fact
    have w19 : w 19 = r 10 := by rv_fact
    have w21 : w 21 = r 2 - 200#64 := by rv_fact
    have kept : Keeps [3, 4, 26, 27] w r := by rv_keeps
    rv_run code' 188 254
    by_cases pushes : isPushOnly sig = true
    · rw [ite_eq_left pushes]
      refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
      exact .done (.inr ⟨found, pushes, rfl, ⟨w2, w8, w9, w18, w21, kept⟩, w19, saved, held⟩)
    · rw [ite_eq_right pushes]
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      exact none saved held ⟨w2, w8, w9, w18, w21, kept⟩ fun h => pushes h.2
  · rw [ite_eq_right found]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    exact none saved held ⟨q2, q8, q9, q18, q21, kept⟩ fun h => found h.1

end BtcLean.Impl.ISA.RV64.Chain
