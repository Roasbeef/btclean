import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# A new node of a `std::list` on RV64

`_List_node_base::_M_hook` puts a node in front of another one. The memory pool calls it with
the anchor of its list of chunks, so the new node becomes the last one.

Checked claims:

* `leads_listHook`: the new node is the one before the anchor, and only the pointers of the new
  node, of the old last node and of the anchor change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {q l : Word} {m : Memory}

/-- `_M_hook` for the node at A0 and the anchor at A1, where `l` is the place of the second
pointer of the anchor and `q` is the old last node. -/
theorem leads_listHook (code : Linked p CoreCoinsRV64.image m) (link : (r 1).toNat % 2 = 0)
    (node : Owned p.readable p.writable 8 (r 10, 16)) (place : r 11 + 8#64 = l)
    (anchor : Owned p.readable p.writable 8 (l, 8)) (last : readLE m l 8 = q)
    (own : Owned p.readable p.writable 8 (q, 8)) :
    Leads p lib ⟨coreRV64ListHookBase, r, m⟩ (Returned ⟨coreRV64ListHookBase, r, m⟩
      [(r 10, 16), (q, 8), (l, 8)] fun _ heap => readLE heap l 8 = r 10) := by
  subst place
  have code' := code .listHook
  rv_run code'
  rv_return
  exact read_eight _ _ _

end BtcLean.Impl.ISA.RV64.Chain
