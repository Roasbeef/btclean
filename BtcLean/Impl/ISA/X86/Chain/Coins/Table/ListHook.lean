import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# A new node of a `std::list` on x86-64

`_List_node_base::_M_hook` puts a node in front of another one. The memory pool calls it with
the anchor of its list of chunks, so the new node becomes the last one.

Checked claims:

* `leads_listHook`: the new node is the one before the anchor, and only the pointers of the new
  node, of the old last node and of the anchor change.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags}
  {fs l q : Word}

set_option maxRecDepth 65536 in
/-- `_M_hook` for the node at `rdi` and the anchor at `rsi`, where `l` is the place of the second
pointer of the anchor and `q` is the old last node. -/
theorem leads_listHook (code : Linked p CoreCoinsAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r) (top : Shown (reads p) 8 (r 4, 8))
    (node : Owned (reads p) (writes p) 8 (r 7, 16)) (place : r 6 + 8#64 = l)
    (anchor : Owned (reads p) (writes p) 8 (l, 8)) (last : readLE m l 8 = q)
    (own : Owned (reads p) (writes p) 8 (q, 8))
    (back : ∀ x ∈ [(r 7, 16), (q, 8), (l, 8)], Apart (r 4, 8) x) :
    Leads p lib ⟨coreAMD64ListHookBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ListHookBase, r, f, m, fs⟩ [(r 7, 16), (q, 8), (l, 8)]
        fun _ heap => readLE heap l 8 = r 7) := by
  subst place
  have one := back _ (.head _)
  have two := back _ (.tail _ (.head _))
  have three := back _ (.tail _ (.tail _ (.head _)))
  have code' := code .listHook
  x_run code'
  x_return
  exact read_eight _ _ _

end BtcLean.Impl.ISA.X86.Chain
