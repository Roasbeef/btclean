import BtcLean.Impl.ISA.RV64.Chain.AcceptSettled
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptNode
import BtcLean.Impl.ISA.RV64.Chain.HeaderGrown
import BtcLean.Impl.ISA.RV64.Chain.HeaderRefusal

/-!
  # The results of maybeAcceptBlockHeader

  A result says what the function returns. It also gives the known chains, the
  status of each block and the last block of the header chain afterwards.

  Checked claims:
  * `HeaderRefusal.congr`, `HeaderPass.congr`: only the status of known blocks
    matters.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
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
  /-- The block is in the index, but not on the header chain, and the header
  chain now ends with it. The function has not checked the header again and has
  not saved the index. It returns true. -/
  | storedBest (some : T h.hash ≠ []) (clean : status h.hash &&& 12#64 = 0#64)
    (off : ¬T h.hash <:+ T H) (follows : Follows T H h) (yes : NodePassed q) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap T status
      pending h.hash
  /-- The block is in the index, but not on the header chain, and its chain has
  no more work. The function has not checked the header again and has not saved
  the index. It returns false and no error. -/
  | storedSide (some : T h.hash ≠ []) (clean : status h.hash &&& 12#64 = 0#64)
    (off : ¬T h.hash <:+ T H) (stays : ¬Follows T H h)
    (no : q 10 = 0#64 ∧ q 11 = 0#64 ∧ q 12 = 0#64) :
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
    (stays : ¬Follows (treeWith T h) H h) (no : q 10 = 0#64 ∧ q 11 = 0#64 ∧ q 12 = 0#64) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap (treeWith T h)
      (statusWith T status h) (fun _ => False) H
  /-- The database has failed. This can only happen if the node had a full block
  that was not in the database yet. The function returns false and an error. -/
  | failed (pass : HeaderPass P fast check skip times good last T status h)
    (full : ∃ K, T K ≠ [] ∧ pending K ∧ status K &&& 1#64 ≠ 0#64)
    (no : q 10 = 0#64 ∧ q 11 ≠ 0#64) :
    NodeOutcome G P m fast check skip times good last T status pending H h q heap (treeWith T h)
      (statusWith T status h) (fun K => K = h.hash ∨ pending K) H

variable {P : HeaderChainParams} {fast check skip : Bool} {times : Nat → Prop}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {T : Hash256 → List BlockHeader}
  {status status' : Hash256 → BitVec 64} {h : BlockHeader} {c : Nat}

/-- Only the status of known blocks matters. -/
theorem HeaderRefusal.congr (bad : HeaderRefusal P fast check skip times good last T status h c)
    (same : ∀ K, T K ≠ [] → status K = status' K) :
    HeaderRefusal P fast check skip times good last T status' h c := by
  cases bad with
  | orphan none => exact .orphan none
  | parent some bad => exact .parent some (same _ some ▸ bad)
  | broken some bad => exact .broken some (same _ some ▸ bad)
  | descends some bad => exact .descends some (same _ some ▸ bad)
  | sanity c bad => exact .sanity c bad
  | context c bad => exact .context c bad

/-- Only the status of known blocks matters. -/
theorem HeaderPass.congr (pass : HeaderPass P fast check skip times good last T status h)
    (same : ∀ K, T K ≠ [] → status K = status' K) :
    HeaderPass P fast check skip times good last T status' h :=
  { pass with
    clean := same _ pass.known ▸ pass.clean
    own := fun some => same _ some ▸ pass.own some }

end BtcLean.Impl.ISA.RV64.Chain
