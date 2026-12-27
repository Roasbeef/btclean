import BtcLean.Impl.ISA.BlockImages.CoreLinksRV64
import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Objects.BytesAt

/-!
# `CBlockIndex::GetBlockHash` in Core on RV64

Checked claims:

* `leads_entryHash`: the function copies the hash of the entry. The compiler has replaced the entry
  by the pointer to its hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8}

set_option maxRecDepth 65536 in
/-- `GetBlockHash` stores the hash at A0. -/
theorem leads_entryHash (host : Host p lib cell m) (code : Linked p CoreLinksRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (text : BytesAt p (r 11) bytes m) (size : bytes.length = 32)
    (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4144#64, 4144) (r 10, 32)) :
    Leads p lib ⟨coreRV64EntryHashBase, r, m⟩
      (Returned ⟨coreRV64EntryHashBase, r, m⟩ [(r 10, 32), (r 2 - 4144#64, 4144)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) bytes heap) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host'
  obtain ⟨⟨shown, fixed⟩, room, -⟩ := id text
  rw [size] at shown fixed
  have live : r 11 ≠ 0#64 := host.live (by region)
  have code' := code .entryHash
  rv_run code'
  refine leads_branch (fun no => absurd no live) fun _ => ?_
  rv_run code'
  have same := text.same
  rv_call leads_copy (n := 32) (al := 1) (be := 8) cover with q heap changes ⟨result, copy⟩
  have code' := code .entryHash
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨by rv_fact, same.copied (size ▸ copy)⟩

end BtcLean.Impl.ISA.RV64.Chain
