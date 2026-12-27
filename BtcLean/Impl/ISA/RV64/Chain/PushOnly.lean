import BtcLean.Impl.ISA.RV64.Chain.PushOnly.Loop

/-!
# Core's push-only test on RV64

Core reads the redeem script of an input only if the script of the input has
nothing but pushes.

Checked claims:

* `leads_isPushOnly`: the machine code of `CScript::IsPushOnly` returns the
  answer of the Lean rule `isPushOnly`. It writes to 208 bytes of its stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {r u : Nat → Word} {ptr cell d s : Word}
  {bytes rest : List UInt8} {m mid heap : Memory}

set_option maxRecDepth 65536 in
/-- `CScript::IsPushOnly` says whether the script has only pushes. -/
theorem leads_isPushOnly (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 208#64, 208))
    (script : ScriptAt p (r 10) bytes m) (limit : bytes.length < 2 ^ 30) :
    Leads p lib ⟨coreRV64IsPushOnlyBase, r, m⟩ (PushBack r bytes m coreRV64IsPushOnlyBase) := by
  obtain ⟨s, text, place⟩ := script.place
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have object := script.object.shown
  have code' := code .isPushOnly
  have begin_ (q : Nat → Word) (heap : Memory) (old : Changes [(r 2 - 32#64, 32)] m heap)
      (q1 : q 1 = r 1) (q2 : q 2 = r 2) (q10 : q 10 = r 10) (q11 : q 11 = s)
      (kept : Keeps CoreSha.saved q r) :
      Leads p lib ⟨coreRV64IsPushOnlyFromBase, q, heap⟩
        (PushBack r bytes m coreRV64IsPushOnlyBase) := by
    have still := changes_frozen (p := p) old (by simpa using by region)
    have host := host.frozen still
    have code := code.frozen still
    have callees := callees.frozen still
    have guardNow := fixed_copy still guardFixed
    have slotNow := host.slotValue
    have text := text.frozen still
    have oldAt := fun _ : Unit => old
    clear old still object
    replace place := fun _ : Unit => place
    have code' := code .isPushOnlyFrom
    rv_run code' 80
    refine leads_pause (known := fun mid => Changes [(r 2 - 96#64, 96)] heap mid ∧
      readLE mid (r 2 - 88#64) 8 = s ∧ PushSaved p lib cell r mid ∧ BytesAt p s bytes mid)
      ⟨by region, by rv_fact, ?_, text⟩ ?_
    · constructor <;> rv_fact
    rintro mid ⟨stores, cursor, saved, text⟩
    have all := (changes_parts (oldAt ()) (qs := [(r 2 - 208#64, 208)])
      (by simpa using by region)).trans (changes_parts stores (by simpa using by region))
    clear stores
    refine pushLoop (rest := bytes) link stack script (place ()) rfl limit le_rfl ⟨rfl, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_, saved, all, rfl,
      s, cursor, text, rfl⟩
    dsimp only
    rv_keeps
  rcases place with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    rv_run code'
    rv_run code'
    refine begin_ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · region
    all_goals rv_fact
  · have off : Apart (r 2 - 32#64, 32) (r 10, 32) :=
      apart_fixed script.object.fixed stack.write (by region) .refl
    rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code'
    rv_run code'
    refine begin_ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · region
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
