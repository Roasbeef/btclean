import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Walk

/-!
  # The two continuations of a round in `GetAncestor` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.GetAncestor

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code behind an entry whose second pointer is known. -/
structure Onward (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (h : Nat) (heap : Memory)
    (post : State → Prop) : Prop where
  /-- The second pointer is loaded and compared. -/
  jump : ∀ v, Walk p lib cell r m e rest h v heap →
    v 10 = (rest.below (skipHeight rest.length)).tip →
    v 13 = BitVec.ofNat 64 (skipHeight (rest.length - 1)) →
    v 14 = BitVec.ofNat 64 (skipHeight rest.length) →
    v 15 = BitVec.ofNat 64 (rest.length - 1) →
    Leads p lib ⟨coreRV64GetAncestorBase + 102#64, v, heap⟩ post
  /-- The walk goes to the previous entry. -/
  step : ∀ v, Walk p lib cell r m e rest h v heap →
    v 15 = BitVec.ofNat 64 (rest.length - 1) →
    Leads p lib ⟨coreRV64GetAncestorBase + 156#64, v, heap⟩ post

end BtcLean.Impl.ISA.RV64.Chain.GetAncestor
