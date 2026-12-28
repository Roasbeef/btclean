import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWitnessRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.DigestLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # btcd's DoubleHashB on RV64

  Checked claims:
  * `leads_doubleHashSlice`: the function returns a new slice with the double hash
    of a byte string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- DoubleHashB from its first instruction to its return. -/
theorem leads_doubleHashSlice (rt : Runtime G) (digest : DigestLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdWitnessRV64.image m)
    (type : Constant S btcdRV64HashBytesTypeBase btcdRV64HashBytesType) {bytes : List UInt8}
    {n : Nat} (length : bytes.length = n)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [(r 10, n)] (G.deep + 104) (3 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (size : r 11 = BitVec.ofNat 64 n) (small : n < 2 ^ 32)
    (shown : Shown G.p.readable 1 (r 10, n)) (value : Symbolic.Bytes m (r 10) bytes) :
    Leads G.p G.lib ⟨btcdRV64DoubleHashSliceBase, r, m⟩
      (Returned G ⟨btcdRV64DoubleHashSliceBase, r, m⟩ [(r 2 + 8#64, 24)] (3 * G.fee) fun q heap =>
        q 11 = 32#64 ∧ q 12 = 32#64 ∧ Fresh G m heap [] (q 10, 32) ∧
          Owned G.p.readable G.p.writable 8 (q 10, 32) ∧
          Symbolic.Bytes heap (q 10) (Sha256.sha256d bytes)) := by
  subst length
  have own : Within S.I (0x4b9000#64, 48) := type.own
  have wide : readLE S.start 0x4b9000#64 8 = 32#64 := type.read 0 8 32 (by decide)
  have len := Sha256.sha256_length bytes
  have len' := Sha256.sha256d_length bytes
  go_start 104
  go_run
  go_call digest.sum256 _ _ _ bytes with q heap hash
  · exact value.same rfl (by region)
  go_run 54
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run
  go_call rt.newObject _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  go_run
  go_call digest.sum256 _ _ _ (Sha256.sha256 bytes) with u heap twice
  · rw [len]
  · rw [len]
    region
  · exact hash.same len (by region)
  go_run 162
  go_copy heap
  go_run
  go_return
  exact ⟨trivial, trivial, made _ (.head _), obj, twice.copy len'.le copy⟩

end BtcLean.Impl.ISA.RV64.Chain
