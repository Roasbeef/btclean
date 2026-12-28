import BtcLean.Impl.ISA.BlockImages.BtcdWitnessAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.DigestLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.HashWords
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # btcd's DoubleHashB on x86-64

  Checked claims:
  * `leads_doubleHashSlice`: the function returns a new slice with the double hash
    of a byte string.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Constant Fresh)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- DoubleHashB from its first instruction to its return. -/
theorem leads_doubleHashSlice (rt : Runtime G) (digest : DigestLibrary G)
    (code : Linked G.p BtcdWitnessAMD64.image m)
    (type : Constant S btcdAMD64HashBytesTypeBase btcdAMD64HashBytesType) {bytes : List UInt8}
    {n : Nat} (length : bytes.length = n)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [(r 0, n)] (G.deep + 112) (3 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (size : r 3 = BitVec.ofNat 64 n) (small : n < 2 ^ 32)
    (shown : Shown (reads G.p) 1 (r 0, n)) (value : Symbolic.Bytes m (r 0) bytes) :
    Leads G.p G.lib ⟨btcdAMD64DoubleHashSliceBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64DoubleHashSliceBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (3 * G.fee)
        fun q heap => q 3 = 32#64 ∧ q 1 = 32#64 ∧ Fresh G.base m heap [] (q 0, 32) ∧
          Owned (reads G.p) (writes G.p) 8 (q 0, 32) ∧
          Symbolic.Bytes heap (q 0) (Sha256.sha256d bytes)) := by
  subst length
  have own : Within S.I (0x9dc320#64, 48) := type.own
  have wide : readLE S.start 0x9dc320#64 8 = 32#64 := type.read 0 8 32 (by decide)
  have len := Sha256.sha256_length bytes
  have len' := Sha256.sha256d_length bytes
  xgo_start 104
  xgo_run
  xgo_call digest.sum256 _ _ _ _ _ bytes with q heap hash
  · exact value.same rfl (by region)
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  have moved : Symbolic.Bytes heap (r 4 + 18446744073709551568#64) (Sha256.sha256 bytes) := by
    xgo_hash hash with len
  xgo_run
  xgo_call digest.sum256 _ _ _ _ _ (Sha256.sha256 bytes) with u heap twice
  · rw [len]
  · rw [len]
    region
  · exact moved.same len (by region)
  xgo_run
  xgo_return
  refine ⟨by xtx_fact, by xtx_fact, made _ (.head _), obj, ?_⟩
  xgo_hash twice with len'

end BtcLean.Impl.ISA.X86.Chain
