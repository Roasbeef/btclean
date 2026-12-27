import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdProcessRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The method Hash of btcutil.Block on RV64

  The structure btcutil.Block stores a pointer to the hash of the block. The method computes the
  hash in the first call.

  Checked claims:
  * `leads_blockHashKnown`: the method returns a stored pointer.
  * `leads_blockHashNew`: it stores and returns the pointer to a new hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader}

set_option maxRecDepth 65536 in
/-- The structure has a pointer to the hash. -/
theorem leads_blockHashKnown (code : Linked G.p BtcdProcessRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 56#64, 8)] [] (G.deep + 512 + 136) 0)
    (cell : Owned G.p.readable G.p.writable 8 (r 10 + 56#64, 8))
    (some : readLE m (r 10 + 56#64) 8 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdRV64BlockHashBase, r, m⟩ (Returned G ⟨btcdRV64BlockHashBase, r, m⟩
      [(r 2 + 8#64, 8), (r 10 + 56#64, 8)] 0 fun q heap =>
        q 10 = readLE m (r 10 + 56#64) 8 ∧
          readLE heap (r 10 + 56#64) 8 = readLE m (r 10 + 56#64) 8) := by
  go_start 136
  go_run
  rw [ite_eq_right some]
  go_run
  go_return
  exact ⟨trivial, by simp only [readMemory]⟩

set_option maxRecDepth 65536 in
/-- The structure has no hash. The method makes a new object for it. -/
theorem leads_blockHashNew (rt : Runtime G) (hashes : HashLibrary G)
    (type : Constant S btcdRV64HashTypeBase btcdRV64HashType)
    (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdProcessRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 56#64, 8)] [] (G.deep + 512 + 136)
      (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (cell : Owned G.p.readable G.p.writable 8 (r 10 + 56#64, 8))
    (own : Within S.I (r 10, 8)) (shown : Shown G.p.readable 8 (r 10, 8))
    (head : HeaderAt G S (S.data (r 10)) h) (first : Shown G.p.readable 1 (S.data (r 10), 1))
    (none : readLE m (r 10 + 56#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64BlockHashBase, r, m⟩ (Returned G ⟨btcdRV64BlockHashBase, r, m⟩
      [(r 2 + 8#64, 8), (r 10 + 56#64, 8)] (2 * G.fee) fun q heap =>
        Fresh G m heap [] (q 10, 32) ∧ Owned G.p.readable G.p.writable 1 (q 10, 32) ∧
          readLE heap (r 10 + 56#64) 8 = q 10 ∧ Symbolic.Bytes heap (q 10) h.hash.bytes) := by
  have flag := rt.flag
  have type₁ : Within S.I (0x4e33c0#64, 48) := type.own
  have size₁ : readLE S.start 0x4e33c0#64 8 = 32#64 := type.read 0 8 32 (by decide)
  go_start 136
  go_run
  go_call rt.newObject _ _ _ 32 1 with q heap ⟨new, obj, zeros⟩
  go_run
  go_call hashes.headerHash _ _ _ h with q₂ heap hash
  · simp only [readMemory]
    decide
  · simpa only [readMemory] using head
  go_run 96
  go_copy heap
  replace hash := hash.copy h.hash.2.le copy
  clear copy
  go_run 178
  go_copy heap
  replace hash := hash.copy h.hash.2.le copy
  clear copy
  go_run 260
  go_copy heap
  replace hash := hash.copy h.hash.2.le copy
  clear copy
  go_run
  go_meet 0x2b7604 [5 ↦ r 10, 10 ↦ q 10] with u heap
  go_run
  go_return
  exact ⟨made _ (.head _), obj, by simp only [readMemory], hash.same h.hash.2 (by region)⟩

end BtcLean.Impl.ISA.RV64.Chain
