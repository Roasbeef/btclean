import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.X86.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # From a hash to a big integer in btcd on x86-64

  HashToBig copies the hash into its frame, reverses the copy and passes it to
  the library as a big-endian number.

  Checked claims:
  * `leads_hashToBig`: the result is a new integer. Its value is the number
    whose little-endian bytes are the hash.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Constant)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- HashToBig reads the hash that RAX points to. -/
theorem leads_hashToBig (rt : Runtime G) (big : BigLibrary G)
    (code : Linked G.p BtcdWorkAMD64.image m)
    (type : Constant S btcdAMD64BigIntTypeBase btcdAMD64BigIntType)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [(r 0, 32)] (G.deep + 104) (2 * G.fee))
    (src : Shown (reads G.p) 1 (r 0, 32)) :
    Leads G.p G.lib ⟨btcdAMD64HashToBigBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64HashToBigBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (2 * G.fee)
        fun q heap => NewBig G m heap (q 0) (number m (r 0) 32)) := by
  have flag := rt.flag
  have own : Within S.I (0xa3f640#64, 48) := type.own
  have size : readLE S.start 0xa3f640#64 8 = 32#64 := type.read 0 8 32 (by decide)
  xgo_start 96
  xgo_run
  refine leads_have (fun heap => reversed heap (r 4 + 18446744073709551568#64) 32 =
    number m (r 0) 32) (reversed_eq fun i lt => ?_) fun value => ?_
  · clear * - lt frame src away
    interval_cases i <;> simp only [readMemory, BitVec.add_assoc, addLiterals, BitVec.add_zero,
      Nat.reduceSub, clip_byte]
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨fresh, obj, zeros⟩
  xgo_run
  refine leads_have (fun heap => reversed heap (r 4 + 18446744073709551568#64) 32 =
    number m (r 0) 32) ((Same.reversed (by region)).trans value) fun value => ?_
  xgo_call big.setBytes _ _ _ _ _ 32 with u heap ⟨len, cap, few, size, room, more, slice, limbs⟩
  xgo_run
  xgo_meet 0x7a37a4 [0, 2] with v heap
  xgo_run
  xgo_return
  refine ⟨u 0, len, cap, made _ (.tail _ (.head _)), made _ (.head _), by region, by region,
    by region, ?_, by omega⟩
  rw [value] at limbs
  constructor
  all_goals try simp only [readMemory]
  · rw [ite_eq_right (by omega)]
    rfl
  · rw [Int.natAbs_natCast]
    exact limbs.same (by region)

end BtcLean.Impl.ISA.X86.Chain
