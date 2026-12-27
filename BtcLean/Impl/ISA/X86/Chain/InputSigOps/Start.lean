import BtcLean.Impl.ISA.RV64.Chain.ScriptFlags
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Finish
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Regs
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Script.SigOps.Witness

/-!
# The test of the flags in Core's witness count for an input on x86-64

`CountWitnessSigOps` counts nothing without `SCRIPT_VERIFY_WITNESS`. With that
flag it asserts `SCRIPT_VERIFY_P2SH`.

Checked claims:

* `witness_low`, `hash_low`: the two bits of the flags in a register of 32 bits.
* `inputStart`: the function returns 0, or it goes on with the script of the
  spent output.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since changes_parts flagArgument taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (countWitnessSigOps countWitnessSigOps_of_witness_false)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r : Nat → Word} {f : Flags} {sig lock : List UInt8} {witness : List (List UInt8)}
  {flags : Script.Flags} {m : Memory}

/-- The witness bit of the flags. -/
theorem witness_low (f : Script.Flags) : (flagArgument f).setWidth 32 &&& 2048#32 =
    if f.witness then 2048#32 else 0 := by
  unfold flagArgument Spend.coreFlagWord
  rcases f with ⟨a, b, c, d, e, f, g⟩
  revert a b c d e f g
  decide +kernel

/-- The script hash bit of the flags. -/
theorem hash_low (f : Script.Flags) : (flagArgument f).setWidth 32 &&& 1#32 =
    if f.p2sh then 1#32 else 0 := by
  unfold flagArgument Spend.coreFlagWord
  rcases f with ⟨a, b, c, d, e, f, g⟩
  revert a b c d e f g
  decide +kernel

/-- The function has a witness to look at. -/
def InputReady (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) : State → Prop :=
  Reached (coreAMD64CountWitnessSigOpsBase + 84#64) fs fun u heap => u 4 = r 4 - 184#64 ∧
    u 3 = r 2 ∧ u 12 = r 6 ∧ u 13 = r 7 ∧ Forward u ∧ InputSaved p fs r m heap ∧
      Changes [(r 4 - 4392#64, 4392)] m heap

set_option maxRecDepth 65536 in
/-- The test of the flags. -/
theorem inputStart (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m)
    (site : InputSite p H r flags sig lock s witness m) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase, r, f, m, fs⟩ fun t =>
      InputBack H r f fs (countWitnessSigOps flags sig lock witness) 0 m t ∨
        flags.witness = true ∧ InputReady p fs r m t := by
  have ⟨link, df, stack, top, taken, _, _, _, _, _, _, _, mask, both, given, built, _⟩ := site
  obtain ⟨one, oneFixed⟩ := given.user
  have wide := witness_low flags
  have hash := hash_low flags
  rw [← mask] at wide hash
  clear mask
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .countWitnessSigOps
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 184#64, 184)] m mid ∧
    InputSaved p fs r m mid) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, saved⟩
  have old := changes_parts (qs := [(r 4 - 4392#64, 4392)]) stores (by simpa using by region)
  clear stores
  have code' := saved.code .countWitnessSigOps
  x_run code' 84 182
  rw [wide]
  cases on : flags.witness
  · refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    x_run code' 182
    rw [countWitnessSigOps_of_witness_false on]
    exact (inputEnd (f := f) (n := 0) host site saved (Since.changes (H := H) old
      (by simpa using taken_part taken (by region))) (by x_fact) (by x_fact) (by x_fact; rfl)).mono
        fun _ => .inl
  · refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    x_run code' 84
    rw [hash, both on]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    exact .done (.inr ⟨rfl, rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, saved,
      old⟩)

end BtcLean.Impl.ISA.X86.Chain
