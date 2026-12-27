import BtcLean.Impl.ISA.RV64.WireFastBlocks
import BtcLean.Impl.ISA.RV64.WirePut
import BtcLean.Impl.ISA.RV64.WireTags

/-!
  # The fast encoder of encoding/binary on RV64

  binary.Write uses this function for the bytes of an integer.

  Checked claims:
  * Every run with a uint32, an int32 or an int64 and the little-endian order
    stores the bytes of the value into the slice and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {n : Integer} {b ptr : Word}
  {msg : List UInt8} {s : State}

/-- Every run with one of the integers stores its bytes into the slice and
returns. -/
theorem fast_run {v : Word} (line : Line p H S 64 msg s.mem)
    (run : Runs Fast.here S.sp S.g s) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (tags : Tags p S.I S.start) (tables : Integer.Loaded n p S.I S.start) (deep : 192 ≤ S.depth)
    (own : GoOwned p H (S.area 64) S.I b n.width s.mem)
    (clear : ∀ r ∈ S.port.parts s.mem, DisjointRead b n.width r.1 r.2)
    (args : Fast.Args (Integer.type n).1 b ptr (word n.width) s)
    (source : Source p H (S.area 64) s.mem ptr n.width) (lined : ptr.toNat % n.width = 0)
    (value : readLE s.mem ptr n.width = v) :
    Served p lib (Filled p H S 56 b (n.encode v) msg s) s := by
  have code := tags.code (btcdRV64BinaryFastBase, btcdRV64BinaryFast) (by simp [tagTexts])
  have order := tags.data (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab)
    (by simp [tagTables])
  have low : Line p H (S.push 184) 248 msg s.mem := line.push (by omega) rfl (by decide)
  have fits : 184 + (S.depth - 184) ≤ S.depth := by omega
  have own' : GoOwned p H ((S.push 184).area 248) S.I b n.width s.mem :=
    own.callee line.frame fits (show 248 ≤ 184 + 64 by decide)
  have mine : Source p H ((S.push 184).area 248) s.mem ptr n.width :=
    source.callee line.frame.held fits (show 248 ≤ 184 + 64 by decide)
  have start : Runs Fast.here ((S.push 184).sp + word 184) (S.push 184).g s :=
    ⟨run.pc, run.stack.trans (S.pop 184), run.thread⟩
  have same {m : Memory} {l : Segwit.Fields} (k : Held p H Fast.layout (S.push 184) s.mem l m)
      (source : Source p H ((S.push 184).area 248) s.mem ptr n.width) :
      readLE m ptr n.width = readLE s.mem ptr n.width := by
    simpa using k.load source 0 n.width (Nat.zero_add _).le
  refine Served.block (Fast.enter (S := S.push 184) low.held code start rfl args)
    fun t ⟨run, args, k⟩ => ?_
  have h : Stand p H Fast.layout (S.push 184) [(b, n.width)] _ _ _ 0 msg t.mem :=
    .own low k (.head _) (List.forall_mem_singleton.mpr own')
    (List.forall_mem_singleton.mpr clear)
  have value := (same k mine).trans value
  have source := mine.grown k.kept.effect.grown
  refine Served.block (Fast.select h.held code tables run args) fun u ⟨run, args, same⟩ => ?_
  rw [← same] at h value source
  refine Served.block (Fast.call h.held code order run args source.1 lined)
    fun x ⟨at_, x10, x11, x12, x14⟩ => ?_
  have h := at_.mem ▸ h
  refine (put_run (v := v) (h.bench.toLine.less (by decide)) at_.run
    (by rw [at_.link]; cases n <;> decide) tables.code (by change 8 ≤ S.depth - 184; omega)
    ((h.bench.extra _ (.head _)).enter h.bench.frame le_rfl (show 24 ≤ 248 by decide))
    (h.bench.clear _ (.head _)) (by rw [x10]; decide) x11 x12
    (x14.trans (congrArg (BitVec.setWidth _) value))).bind fun y put => ?_
  have effect := put.effect
  rw [n.encode_length v] at effect
  have h := h.pass (rs := [(8, 16)]) effect put.took (of_decide_eq_true rfl) (by decide)
  refine Served.block (Fast.leave h.held code even (at_.link ▸ put.back)) fun z ⟨run, same⟩ =>
    .done ?_
  have stored := put.stored
  rw [← same] at h stored
  exact h.filled line (by change 184 ≤ S.depth; omega)
    ⟨run.pc, run.stack.trans (S.pop 184).symm, run.thread⟩ stored (n.encode_length v)

end BtcLean.Impl.ISA.RV64.Wire
