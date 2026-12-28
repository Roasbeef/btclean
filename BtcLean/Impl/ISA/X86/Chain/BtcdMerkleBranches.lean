import BtcLean.Crypto.Merkle
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.HashWords
import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes

/-!
  # The hash of two merkle nodes in btcd on x86-64

  HashMerkleBranches copies two hashes into a new array of 64 bytes and calls
  DoubleHashRaw.

  Checked claims:
  * `leads_merkleBranches`: the result is `Merkle.combine` of the two hashes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {a b : Hash256} {f : Flags}
  {fs : Word}

set_option maxRecDepth 65536 in
/-- HashMerkleBranches gets the addresses of two hashes. -/
theorem leads_merkleBranches (rt : Runtime G) (msg : MessageLibrary G)
    (code : Linked G.p BtcdMerkleAMD64.image m) (types : MerkleTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 48)] [(r 0, 32), (r 3, 32)] (G.deep + 112) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (far : Away (r 4 + 8#64, 48) [(r 0, 32), (r 3, 32)])
    (left : Shown (reads G.p) 1 (r 0, 32)) (right : Shown (reads G.p) 1 (r 3, 32))
    (one : Symbolic.Bytes m (r 0) a.bytes) (two : Symbolic.Bytes m (r 3) b.bytes) :
    Leads G.p G.lib ⟨btcdAMD64MerkleBranchesBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64MerkleBranchesBase, r, f, m, fs⟩ [(r 4 + 8#64, 48)] (2 * G.fee)
        fun _ heap => Symbolic.Bytes heap (r 4 + 8#64) (Merkle.combine a b).bytes) := by
  have own : Within S.I (0x9e1860#64, 48) := types.branches.own
  have size : readLE S.start 0x9e1860#64 8 = 64#64 := types.branches.read 0 8 64 (by decide)
  xgo_start 104
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 64 8 with q heap ⟨new, obj, _⟩
  xgo_run
  rw [ite_eq_right (ne_of_apart (n := 64) (k := 32) (by region) (by decide) (by decide))]
  replace one := one.same (heap := heap) a.length_val (by region)
  replace two := two.same (heap := heap) b.length_val (by region)
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap (r 0) a.bytes)
    (one.same a.length_val (by region)) fun one => ?_
  xgo_call rt.memmove _ _ _ _ _ 32 with q' heap copy
  replace two := two.same (heap := heap) b.length_val (by region)
  replace one : Symbolic.Bytes heap (q 0) a.bytes := one.copy a.length_val.le copy
  xgo_run
  rw [ite_eq_right (ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide))]
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap (r 3) b.bytes)
    (two.same b.length_val (by region)) fun two => ?_
  xgo_call rt.memmove _ _ _ _ _ 32 with v heap copy
  replace one := one.same (heap := heap) a.length_val (by region)
  replace two := two.copy b.length_val.le copy
  xgo_run
  refine leads_have (fun heap => Message G S heap
    [(q 0, 64), (r 4 + 18446744073709551584#64, 16)] (r 4 + 18446744073709551584#64)
    (a.bytes ++ b.bytes)) ?_ fun value => ?_
  · refine .branches (q 0) _ ?_ ?_ (by simp [a.length_val, b.length_val]) (by region) (by region)
      (by region) (.append (one.same a.length_val (by region)) ?_)
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
    · rw [a.length_val]
      exact two.same b.length_val (by region)
  xgo_call msg.doubleHash _ _ _ _ _ [(q 0, 64), (r 4 + 18446744073709551584#64, 16)]
    (a.bytes ++ b.bytes) with u heap hash
  have len : (Merkle.combine a b).bytes.length = 32 := (Merkle.combine a b).length_val
  change Symbolic.Bytes _ _ (Merkle.combine a b).bytes at hash
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap (r 4 + 8#64) (Merkle.combine a b).bytes)
    (by xgo_hash hash with len) fun hash => ?_
  xgo_return
  exact hash

end BtcLean.Impl.ISA.X86.Chain
