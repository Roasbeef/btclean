import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # From a hash to a big integer in btcd on RV64

  HashToBig copies the hash into its frame, reverses the copy and passes it to
  the library as a big-endian number.

  Checked claims:
  * `leads_hashToBig`: the result is a new integer. Its value is the number
    whose little-endian bytes are the hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- HashToBig reads the hash that A0 points to. -/
theorem leads_hashToBig (rt : Runtime G) (big : BigLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdWorkRV64.image m)
    (type : Constant S btcdRV64BigIntTypeBase btcdRV64BigIntType)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [(r 10, 32)] (G.deep + 96) (2 * G.fee))
    (src : Shown G.p.readable 1 (r 10, 32)) :
    Leads G.p G.lib ⟨btcdRV64HashToBigBase, r, m⟩
      (Returned G ⟨btcdRV64HashToBigBase, r, m⟩ [(r 2 + 8#64, 8)] (2 * G.fee) fun q heap =>
        NewBig G m heap (q 10) (number m (r 10) 32)) := by
  have flag := rt.flag
  have own : Within S.I (0x51bf40#64, 48) := type.own
  have size : readLE S.start 0x51bf40#64 8 = 32#64 := type.read 0 8 32 (by decide)
  go_start 96
  go_run 36
  go_copy heap
  go_run
  refine leads_have (fun heap => reversed heap (r 2 + 18446744073709551576#64) 32 =
    number m (r 10) 32) (reversed_eq fun i lt => ?_) fun value => ?_
  · clear * - lt copy away frame now
    interval_cases i <;> simp only [readMemory, BitVec.add_assoc, addLiterals, BitVec.add_zero,
      Nat.reduceSub, clip_byte]
  go_call rt.newObject _ _ _ 32 8 with q heap ⟨fresh, obj, zeros⟩
  go_run
  refine leads_have (fun heap => reversed heap (r 2 + 18446744073709551576#64) 32 =
    number m (r 10) 32) ((Same.reversed (by region)).trans value) fun value => ?_
  go_call big.setBytes _ _ _ 32 with u heap ⟨len, cap, few, size, room, more, slice, limbs⟩
  go_run
  go_meet 0x2db736 [5, 10] with v heap
  go_run
  go_return
  refine ⟨u 10, len, cap, made _ (.tail _ (.head _)), made _ (.head _), by region, by region,
    by region, ?_, le_trans few (by decide)⟩
  rw [value] at limbs
  constructor
  all_goals try simp only [readMemory]
  · rw [ite_eq_right (by omega)]
    rfl
  · rw [Int.natAbs_natCast]
    exact limbs.same (by region)

end BtcLean.Impl.ISA.RV64.Chain
