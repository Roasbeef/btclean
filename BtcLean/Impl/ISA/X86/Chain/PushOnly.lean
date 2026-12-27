import BtcLean.Impl.ISA.X86.Chain.PushOnly.Loop

/-!
# Core's push-only test on x86-64

Core reads the redeem script of an input only if the script of the input has
nothing but pushes.

Checked claims:

* `leads_isPushOnly`: the machine code of `CScript::IsPushOnly` returns the
  answer of the Lean rule `isPushOnly`. It writes to 152 bytes of its stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ScriptAt changes_frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {bytes : List UInt8}

set_option maxRecDepth 65536 in
/-- `CScript::IsPushOnly` says whether the script has only pushes. -/
theorem leads_isPushOnly (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152))
    (top : Shown (reads p) 8 (r 4, 8)) (script : ScriptAt (user p) (r 7) bytes m) :
    Leads p lib ⟨coreAMD64IsPushOnlyBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64IsPushOnlyBase, r, f, m, fs⟩ [(r 4 - 152#64, 152)] fun q _ =>
        q 0 = if isPushOnly bytes then 1#64 else 0#64) := by
  obtain ⟨s, text, place⟩ := script.place
  have small := script.small
  have ⟨shown, fixed⟩ := script.object.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isPushOnly
  have start (q : Nat → Word) (g : Flags) (heap : Memory) (q4 : q 4 = r 4) (q7 : q 7 = r 7)
      (q6 : q 6 = s) (kept : Keeps [3, 5, 12, 13, 14, 15] q r) (df : Forward q)
      (changes : Changes [(r 4 - 24#64, 24)] m heap) (code : Linked p CoreConnectAMD64.image heap)
      (callees : Linked p CoreBlockAMD64.image heap) :
      Leads p lib ⟨coreAMD64IsPushOnlyFromBase, q, g, heap, fs⟩
        (Returned saved ⟨coreAMD64IsPushOnlyBase, r, f, m, fs⟩ [(r 4 - 152#64, 152)] fun q _ =>
          q 0 = if isPushOnly bytes then 1#64 else 0#64) := by
    have code' := code .isPushOnlyFrom
    replace place := fun _ : Unit => place
    have text := text.frozen (changes_frozen (p := user p) changes (by simpa using by region))
    x_run code' 82
    refine PushOnly.loop (rest := bytes) host link stack top script (place ()) small
      ⟨⟨code, callees, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, ?_, ?_⟩
    case refine_11 =>
      rw [show readLE _ (r 4 - 48#64) 8 = s by x_fact]
      exact text
    all_goals x_fact
  rcases place with ⟨size, le, rfl⟩ | ⟨size, start_⟩
  · x_run code' 33 36
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    x_run code'
    x_run code'
    refine start _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ code callees
    all_goals x_fact
  · x_run code' 33 36
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code'
    x_run code'
    refine start _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ code callees
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
