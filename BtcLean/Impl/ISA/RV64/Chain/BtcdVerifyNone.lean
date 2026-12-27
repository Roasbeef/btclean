import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace
import BtcLean.Impl.ISA.RV64.Chain.VerifyResult

/-!
  # btcd's verifyReorganizationValidity without a block

  The function getReorganizeNodes returns two empty lists if a block of the other branch is
  known to be invalid.

  Checked claims:
  * `leads_verifyEmpty`: for two empty lists the function returns empty slices and no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {D L back : Word}

/-- Two empty lists, and no array. -/
abbrev noPlace (D L back : Word) : VerifyPlace := ⟨D, L, [], [], [], [], 0#64, 0#64, 0#64, back⟩

set_option maxRecDepth 65536 in
/-- For two empty lists the function returns empty slices and no error. -/
theorem leads_verifyEmpty (code : Linked G.p VerifyPart.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [(D, 48), (L, 48)] (G.deep + 408) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) (one : r 11 = D) (two : r 12 = L)
    (lists : SwitchLists G m D L [] [] [] []) :
    Leads G.p G.lib ⟨0x2ddcb0#64, r, m⟩ (Returned G ⟨0x2ddcb0#64, r, m⟩ [(r 2 + 8#64, 24)] 0
      fun q _ => VerifyResult (noPlace D L back) q) := by
  have shownD := lists.shown _ (.head _)
  have shownL := lists.shown _ (.tail _ (.head _))
  have size₁ : readLE m (D + 40#64) 8 = 0#64 := lists.one.size
  have size₂ : readLE m (L + 40#64) 8 = 0#64 := lists.two.size
  subst one two
  go_start 408
  go_run
  go_return
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
