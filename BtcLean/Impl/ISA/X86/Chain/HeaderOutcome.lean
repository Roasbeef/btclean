import BtcLean.Impl.ISA.RV64.Chain.HeaderChoice
import BtcLean.Impl.ISA.X86.Chain.AcceptSettled
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptNode

/-!
  # The results of maybeAcceptBlockHeader on x86-64

  A result says what the function returns. It also gives the known chains, the
  status of each block and the last block of the header chain afterwards. Only
  the registers and the address of the error type differ from RV64.

  Checked claims:
  * `NodeOutcome.choice`: if all known chains are valid and the header chain is
    preferred among them, then this still holds behind the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain
  (Follows HeaderChoice HeaderPass HeaderRefusal HeaderTree statusWith treeWith)
open BtcLean.Consensus
open Go

/-- The function gets the header `h`. Before the call, the chain that ends with
the block `K` is `T K`, and its status is `status K`. The block is `pending` if
the database does not have it yet. The header chain ends with the block `H`. The
last four arguments are these values after the call. -/
inductive NodeOutcome (G : Program) (P : HeaderChainParams) (m : Memory) (fast check skip : Bool)
    (times : Nat → Prop) (good : Nat → Hash256 → Bool) (last : Option Nat → Prop)
    (T : Hash256 → List BlockHeader) (status : Hash256 → Word) (pending : Hash256 → Prop)
    (H : Hash256) (h : BlockHeader) (q : Nat → Word) (heap : Memory) :
    (Hash256 → List BlockHeader) → (Hash256 → Word) → (Hash256 → Prop) → Hash256 → Prop
  /-- The function returns an error with the code `c`. -/
  | refused (c : Nat) (bad : HeaderRefusal P fast check skip times good last T status h c)
    (error : Refused G m (some c) q heap) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap T status
      pending H
  /-- The block is on the header chain. The function returns true. -/
  | known (some : T h.hash ≠ []) (clean : status h.hash &&& 12#64 = 0#64) (on : T h.hash <:+ T H)
    (yes : NodePassed q) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap T status
      pending H
  /-- The header chain now ends with the new block. The function returns true. -/
  | best (pass : HeaderPass P fast check skip times good last T status h)
    (follows : Follows (treeWith T h) H h) (yes : NodePassed q) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap (treeWith T h)
      (statusWith T status h) (fun _ => False) h.hash
  /-- The chain of the new block has no more work. The function returns false and
  no error. -/
  | side (pass : HeaderPass P fast check skip times good last T status h)
    (stays : ¬Follows (treeWith T h) H h) (no : q 0 = 0#64 ∧ q 3 = 0#64 ∧ q 1 = 0#64) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap (treeWith T h)
      (statusWith T status h) (fun _ => False) H
  /-- The database has failed. This can only happen if the node had a full block
  that was not in the database yet. The function returns false and an error. -/
  | failed (pass : HeaderPass P fast check skip times good last T status h)
    (full : ∃ K, T K ≠ [] ∧ pending K ∧ status K &&& 1#64 ≠ 0#64)
    (no : q 0 = 0#64 ∧ q 3 ≠ 0#64) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap (treeWith T h)
      (statusWith T status h) (fun K => K = h.hash ∨ pending K) H

variable {G : Program} {P : HeaderChainParams} {m heap : Memory} {skip : Bool}
  {times : Nat → Prop} {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}
  {T T' : Hash256 → List BlockHeader} {status status' : Hash256 → BitVec 64}
  {pending pending' : Hash256 → Prop} {H H' : Hash256} {h : BlockHeader} {q : Nat → Word}

/-- The header chain is still the preferred one behind the function. If the block
is known, its node must have the same header. This only fails if two headers have
the same hash. -/
theorem NodeOutcome.choice
    (outcome : NodeOutcome G P m false true skip times good last T status pending H h q heap T'
      status' pending' H')
    (before : HeaderChoice P T status pending H) (tree : HeaderTree P T)
    (limit : P.pow.powLimit < 2 ^ 256)
    (same : T h.hash ≠ [] → T h.hash = h :: T h.prevBlockHash) :
    HeaderChoice P T' status' pending' H' := by
  -- The registers do not matter for the choice.
  cases outcome with
  | refused | known => exact before
  | best pass follows =>
    exact (RV64.Chain.NodeOutcome.best (G := G.base) (m := m) (heap := heap)
      (q := fun j => if j = 10 then 1 else 0) pass follows ⟨rfl, rfl, rfl⟩).choice before tree limit
        same
  | side pass stays =>
    exact (RV64.Chain.NodeOutcome.side (G := G.base) (m := m) (q := fun _ => 0) (heap := heap) pass
      stays ⟨rfl, rfl, rfl⟩).choice before tree limit same
  | failed pass full =>
    exact (RV64.Chain.NodeOutcome.failed (G := G.base) (m := m) (heap := heap)
      (q := fun j => if j = 10 then 0 else 1) pass full ⟨rfl, by decide⟩).choice before tree limit
        same

end BtcLean.Impl.ISA.X86.Chain
