import BtcLean.Crypto.Merkle
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # A node of the merkle tree in btcd on RV64

  HashMerkleBranches copies its two arguments to a new array and hashes it.

  Checked claims:
  * `leads_merkleBranches`: the result is the node over the two hashes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {a b : Hash256}

set_option maxRecDepth 65536 in
/-- HashMerkleBranches gets the addresses of two hashes. -/
theorem leads_merkleBranches (rt : Runtime G) (msg : MessageLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (types : MerkleTypes S)
    (ready : Ready G S r m [(r 2 + 8#64, 48)] [(r 10, 32), (r 11, 32)] (G.deep + 104) (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (far : Away (r 2 + 8#64, 48) [(r 10, 32), (r 11, 32)])
    (left : Shown G.p.readable 1 (r 10, 32)) (right : Shown G.p.readable 1 (r 11, 32))
    (one : Symbolic.Bytes m (r 10) a.bytes) (two : Symbolic.Bytes m (r 11) b.bytes) :
    Leads G.p G.lib ⟨btcdRV64MerkleBranchesBase, r, m⟩
      (Returned G ⟨btcdRV64MerkleBranchesBase, r, m⟩ [(r 2 + 8#64, 48)] (2 * G.fee) fun _ heap =>
        Symbolic.Bytes heap (r 2 + 8#64) (Merkle.combine a b).bytes) := by
  have own : Within S.I (0x4aed20#64, 48) := types.branches.own
  have size : readLE S.start 0x4aed20#64 8 = 64#64 := types.branches.read 0 8 64 (by decide)
  go_start 104
  go_run 46
  go_zero heap
  go_run
  go_call rt.newObject _ _ _ 64 8 with q heap ⟨new, obj, _⟩
  go_run
  rw [ite_eq_right (ne_of_apart (n := 32) (k := 64) (by region) (by decide) (by decide))]
  replace one := one.same (heap := heap) a.length_val (by region)
  replace two := two.same (heap := heap) b.length_val (by region)
  go_run
  go_call rt.memmove _ _ _ 32 with q' heap copy
  replace two := two.same (heap := heap) b.length_val (by region)
  replace one : Symbolic.Bytes heap (q 10) a.bytes :=
    (one.same (heap := Btcd.RiscV.storeLE 8 _ (r 2 + 18446744073709551608#64) (q 10))
      a.length_val (by region)).copy a.length_val.le copy
  go_run
  rw [ite_eq_right (ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide))]
  go_run
  go_call rt.memmove _ _ _ 32 with v heap copy
  replace one := one.same (heap := heap) a.length_val (by region)
  replace two := two.copy b.length_val.le copy
  go_run
  refine leads_have (fun heap => Message G S heap
    [(q 10, 64), (r 2 + 18446744073709551512#64, 104)] (r 2 + 18446744073709551592#64)
    (a.bytes ++ b.bytes)) ?_ fun value => ?_
  · refine .branches (q 10) _ ?_ ?_ (by simp [a.length_val, b.length_val]) (by region) (by region)
      (by region) (.append (one.same a.length_val (by region)) ?_)
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
    · rw [a.length_val]
      exact two.same b.length_val (by region)
  go_call msg.doubleHash _ _ _ [(q 10, 64), (r 2 + 18446744073709551512#64, 104)]
    (a.bytes ++ b.bytes) with u heap hash
  have len : (Merkle.combine a b).bytes.length = 32 := (Merkle.combine a b).length_val
  change Symbolic.Bytes _ _ (Merkle.combine a b).bytes at hash
  go_run 172
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run 254
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run
  go_return
  exact hash

end BtcLean.Impl.ISA.RV64.Chain
