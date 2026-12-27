import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Finish
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.ScriptFlags
import BtcLean.Script.SigOps.Witness

/-!
# The test of the flags in Core's witness count for an input

`CountWitnessSigOps` counts nothing without `SCRIPT_VERIFY_WITNESS`. With that
flag it asserts `SCRIPT_VERIFY_P2SH`.

Checked claims:

* `inputStart`: the function returns 0, or it goes on with the script of the
  spent output.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d s : Word} {program sig lock data : List UInt8} {witness : List (List UInt8)}
  {flags : Flags} {v c n cost spent : Nat} {m mid heap : Memory}

/-- The witness bit of the flags. -/
theorem witness_bit (f : Flags) : 2048#64 &&& flagArgument f = if f.witness then 2048#64 else 0 :=
    by
  unfold flagArgument Spend.coreFlagWord
  rcases f with ⟨a, b, c, d, e, f, g⟩
  revert a b c d e f g
  decide +kernel

/-- The script hash bit of the flags. -/
theorem hash_bit (f : Flags) : flagArgument f &&& 1#64 = if f.p2sh then 1#64 else 0 := by
  unfold flagArgument Spend.coreFlagWord
  rcases f with ⟨a, b, c, d, e, f, g⟩
  revert a b c d e f g
  decide +kernel

/-- The registers while the function has a witness to look at. -/
def InputRegs (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 208#64 ∧ u 8 = r 2 - 184#64 ∧ u 9 = r 12 ∧ u 18 = cell ∧ u 21 = r 2 - 200#64 ∧
    Keeps [3, 4, 26, 27] u r

/-- The function has prepared the call for the script of the spent output. -/
def InputReady (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory) :
    State → Prop :=
  Reached (coreRV64CountWitnessSigOpsBase + 88#64) fun u heap => InputRegs cell r u ∧
    u 19 = r 10 ∧ u 20 = r 11 ∧ InputSaved p lib cell r heap ∧
    Changes [(r 2 - 4416#64, 4416)] m heap

set_option maxRecDepth 65536 in
/-- The test of the flags. -/
theorem inputStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m)
    (site : InputSite p lib H r flags sig lock s witness m) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase, r, m⟩ fun t =>
      InputBack H r (countWitnessSigOps flags sig lock witness) 0 m t ∨
        flags.witness = true ∧ InputReady p lib cell r m t := by
  obtain ⟨link, stack, taken, sigAt, sigSmall, lockAt, offLock, offText, items, itemSmall, mask,
    both, built, room⟩ := site
  have wide := witness_bit flags
  have hash := hash_bit flags
  generalize flagArgument flags = f at mask wide hash
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .countWitnessSigOps
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 208#64, 208)] m mid ∧
    InputSaved p lib cell r mid ∧ Built p lib emptyWitnessGuard mid) ⟨by region, ?_, built⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved, built⟩
  have part : Part (r 2 - 208#64, 208) (r 2 - 4416#64, 4416) := by region
  have old := changes_parts (qs := [(r 2 - 4416#64, 4416)]) stores (by simpa using part)
  clear stores
  replace old := fun _ : Unit => old
  rv_call (leads_acquire built) with q heap changes result
  have still := changes_frozen (p := p) changes (by simp)
  have saved := saved.copied still (changes_copy changes (by simp))
  have old' := (old ()).trans (changes_parts changes (by simp))
  clear changes still old
  replace old := fun _ : Unit => old'
  clear old'
  have code' := saved.code .countWitnessSigOps
  rv_run code' 88 192
  rv_run code' 88 192
  cases on : flags.witness
  · rw [show 2048#64 &&& f = 0#64 by rw [wide, on]; rfl]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rv_run code' 138
    refine .mono (inputEnd (n := 0) link stack saved (Since.changes (H := H) (old ())
      (by simpa using taken)) (by rv_fact) (by rv_fact) (by rv_fact; rfl) (by rv_keeps)) ?_
    rw [countWitnessSigOps_of_witness_false on]
    exact fun _ => .inl
  · rw [show 2048#64 &&& f = 2048#64 by rw [wide, on]; rfl]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    rv_run code' 88
    rw [show f &&& 1#64 = 1#64 by rw [hash, both on]; rfl]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    rv_run code' 88
    exact .done (.inr ⟨rfl, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by dsimp only; rv_keeps⟩, by rv_fact, by rv_fact, saved, old ()⟩)

end BtcLean.Impl.ISA.RV64.Chain
