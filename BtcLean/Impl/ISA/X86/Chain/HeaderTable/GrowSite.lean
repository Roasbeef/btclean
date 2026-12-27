import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The nodes and the new array while the header table grows on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the loop needs. The object is at `h`. The new array at `b` has `n` words. The space
of the links lies above the stack of the function, which ends with the return address. -/
structure GrowSite (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (r : Nat → Word) (m : Memory) : Prop
    extends LinkSpace (user p) h b n ks fun _ => r 4 + 8#64 where
  /-- The code. -/
  code : Linked p CoreIndexAMD64.image m
  /-- The nodes. -/
  nodes : ∀ x ∈ ks, NodeAt (user p) x (name x) m

end BtcLean.Impl.ISA.X86.Chain
