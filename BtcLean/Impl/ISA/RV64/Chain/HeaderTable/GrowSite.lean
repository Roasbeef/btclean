import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace

/-!
  # The nodes and the new array while the header table grows on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the loop needs. The object is at `h`. The new array at `b` has `n` words. -/
structure GrowSite (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (r : Nat → Word) (m : Memory) : Prop
    extends LinkSpace p h b n ks r where
  /-- The code. -/
  code : Linked p CoreIndexRV64.image m
  /-- The nodes. -/
  nodes : ∀ x ∈ ks, NodeAt p x (name x) m

end BtcLean.Impl.ISA.RV64.Chain
