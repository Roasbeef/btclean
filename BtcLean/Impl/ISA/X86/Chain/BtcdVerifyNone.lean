import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifyResult

/-!
  # btcd's verifyReorganizationValidity for two empty lists on x86-64

  Checked claims:
  * `leads_verifyEmpty`: for two empty lists the function returns empty slices and no error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {o : Flags} {m : Memory}
  {D L back base fs : Word}

/-- Two empty lists, and no array. -/
abbrev noPlace (D L back base : Word) : VerifyPlace :=
  ⟨⟨D, L, [], [], [], [], 0#64, 0#64, 0#64, back⟩, base⟩

set_option maxRecDepth 65536 in
/-- For two empty lists the function returns empty slices and no error. -/
theorem leads_verifyEmpty (code : Linked G.p VerifyPart.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 48)] [(D, 48), (L, 48)] (G.deep + 408) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48)) (one : r 3 = D) (two : r 1 = L)
    (lists : SwitchLists G m D L [] [] [] []) :
    Leads G.p G.lib ⟨0x7a63c0#64, r, o, m, fs⟩ (Returned G ⟨0x7a63c0#64, r, o, m, fs⟩
      [(r 4 + 8#64, 48)] 0 fun q heap => VerifyResult (noPlace D L back base) q heap) := by
  have shownD := lists.shown _ (.head _)
  have shownL := lists.shown _ (.tail _ (.head _))
  have size₁ : readLE m (D + 40#64) 8 = 0#64 := lists.one.size
  have size₂ : readLE m (L + 40#64) 8 = 0#64 := lists.two.size
  subst one two
  xgo_start 400
  xgo_run
  xgo_return
  constructor <;> simp only [↓readPut, readKnown, readMemory] <;> rfl

end BtcLean.Impl.ISA.X86.Chain
