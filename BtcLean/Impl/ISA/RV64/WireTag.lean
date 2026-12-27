import BtcLean.Impl.ISA.RV64.WireFast
import BtcLean.Impl.ISA.RV64.WireLend
import BtcLean.Impl.ISA.RV64.WireSent
import BtcLean.Impl.ISA.RV64.WireSize
import BtcLean.Impl.ISA.RV64.WireTagBlocks
import BtcLean.Impl.ISA.X86.WireNumber

/-!
  # binary.Write of an integer on RV64

  The callback of calcSignatureHash uses binary.Write for the hash type, and the
  BIP341 signature hash also for the version of the transaction. The hash of the
  input amounts uses it for each amount.

  Checked claims:
  * Every run with one of these integers appends its bytes to the writer and
    returns a nil error. The slice for the bytes comes from the allocator and
    the caller sees no trace of it.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {n : Integer} {ptr : Word}
  {d : Nat} {msg : List UInt8} {s : State}

/-- Every run of binary.Write with one of the integers appends its bytes to the
writer and returns nil. -/
theorem tag_run {v : Word} (line : Line p H S 56 msg s.mem) (run : Runs Tag.here S.sp S.g s)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (serves : S.Serves p lib H d) (pool : Pool p lib H d)
    (tags : Tags p S.I S.start) (tables : Integer.Loaded n p S.I S.start)
    (maker : Linked p S.I S.start (btcdRV64MakeSliceBase, btcdRV64MakeSlice))
    (deep : d + 208 ≤ S.depth ∧ 400 ≤ S.depth) (args : Tag.Args (Integer.type n).1 S.tab S.d ptr s)
    (source : Source p H (S.area 56) s.mem ptr n.width) (lined : ptr.toNat % n.width = 0)
    (value : readLE s.mem ptr n.width = v) (short : S.kind.Fits (msg.length + n.width))
    (room : H.charge n.width + S.kind.fee ≤ H.room s.mem) :
    Served p lib (Sent p H S 48 (H.charge n.width + S.kind.fee) (msg ++ n.encode v) s) s := by
  have wide : n.width = 4 ∨ n.width = 8 := by cases n <;> decide
  have code := tags.code (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite) (by simp [tagTexts])
  have size := tags.code (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize)
    (by simp [tagTexts])
  have byte := tags.data (btcdRV64ByteTypeBase, btcdRV64ByteType) (by simp [tagTables])
  have low : Line p H (S.push 208) 264 msg s.mem := line.push (by omega) rfl (by decide)
  have fits : 208 + (S.depth - 208) ≤ S.depth := by omega
  have inner : d ≤ (S.push 208).depth := by change d ≤ S.depth - 208; omega
  have source : Source p H ((S.push 208).area 264) s.mem ptr n.width :=
    source.callee line.frame.held fits (show 264 ≤ 208 + 56 by decide)
  have start : Runs Tag.here ((S.push 208).sp + word 208) (S.push 208).g s :=
    ⟨run.pc, run.stack.trans (S.pop 208), run.thread⟩
  have same {m heap : Memory} {l : Segwit.Fields} {cost : Nat}
      (k : Method.Kept p H Tag.layout (S.push 208).sp (S.push 208).g (S.push 208).depth
        (S.push 208).I (S.push 208).start m l cost heap)
      (source : Source p H ((S.push 208).area 264) m ptr n.width) :
      readLE heap ptr n.width = readLE m ptr n.width :=
    k.effect.read source.2.1 (k.clear source)
  refine Served.block (Tag.measure (S := S.push 208) low.held code start rfl args)
    fun t ⟨m, k, at_, t10⟩ => ?_
  obtain rfl := at_.mem
  have value := (same k.kept source).trans value
  have source := source.grown k.kept.effect.grown
  have h : Stand p H Tag.layout (S.push 208) [] _ _ _ 0 msg t.mem := .start low k (by field_mem)
  have still := (low.stores (k := 208) (n := 48) k.writes).2.2.1
  refine (size_run (n := n) (h.bench.toLine.less (by decide)) at_.run (by rw [at_.link]; decide)
    size tables t10).bind fun u ⟨run, u10, u11, effect⟩ => ?_
  have value := (same (h.held.kept.step (rs := [(8, 16)]) ⟨effect.grown, effect.kept⟩
    (of_decide_eq_true rfl) (by decide)) source).trans value
  have source := source.grown effect.grown
  have still := (h.still (rs := [(8, 16)]) effect (by decide)).trans still
  have h := h.quiet (rs := [(8, 16)]) effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (Tag.alloc h.held code (at_.link ▸ run) u10
    (wide.imp (congrArg word) (congrArg word)) u11) fun x ⟨m, k, at_, x10, x11, x12⟩ => ?_
  obtain rfl := at_.mem
  have value := (same k.kept source).trans value
  have source := source.grown k.kept.effect.grown
  have still := (h.steady k).trans still
  have h := h.turn k (by field_mem)
  have answers := pool.make S.I S.start n.width x ⟨at_.run.pc, maker.now h.bench.frame,
    by rw [at_.link]; decide, by
      rw [at_.run.stack, at_.run.thread]
      exact h.bench.frame.enter inner (show 32 ≤ 264 by decide)⟩ x10 (byte.now h.bench.frame) byte.1
    x11 x12 (by omega) (by omega) (by have := h.bench.effect.grown.room; omega)
  refine answers.run fun y ⟨back, grant, effect⟩ => ?_
  rw [at_.run.stack] at effect
  have value := (same (h.held.kept.step (rs := [(8, 24)]) ⟨effect.grown, effect.kept⟩
    (of_decide_eq_true rfl) (by decide)) source).trans value
  have source := source.grown effect.grown
  have grant := grant.earlier h.bench.effect.grown
  have still := (h.still (rs := [(8, 24)]) effect (by decide)).trans still
  have h := h.quiet (rs := [(8, 24)]) effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (Tag.fast h.held code (at_.back back) rfl) fun z ⟨m, k, at_, args⟩ => ?_
  obtain rfl := at_.mem
  have value := (same k.kept source).trans value
  have source := source.grown k.kept.effect.grown
  have grant := grant.later k.kept.effect.grown
  have still := (h.steady k).trans still
  have h := h.turn k (by field_mem)
  have lent := h.lend grant low still
  refine (fast_run (v := v) (lent.bench.toLine.less (by decide)) at_.run (by rw [at_.link]; decide)
    tags tables (by change 192 ≤ S.depth - 208; omega)
    ((lent.bench.extra _ (.head _)).enter lent.bench.frame le_rfl (show 64 ≤ 264 by decide))
    (lent.bench.clear _ (.head _)) args (source.enter lent.bench.frame le_rfl
    (show 64 ≤ 264 by decide))
    lined value).bind fun q filled => ?_
  have width : (n.encode v).length = n.width := n.encode_length v
  have effect := filled.effect
  rw [width] at effect
  have lent := lent.pass (rs := [(8, 56)]) effect filled.took (of_decide_eq_true rfl) (by decide)
  refine Served.block (Tag.send lent.bench.toLine lent.held code serves (at_.link ▸ filled.back))
    fun r ⟨at_, r10, r11, r12, r13⟩ => ?_
  have cash := h.bench.effect.grown.room
  refine lent.write (input := n.encode v) serves at_ (by decide) inner r10 r11 (by rw [r12, width])
    (by rw [r13, word, BitVec.toNat_ofNat]) (by rw [width]; omega)
    (by rw [width]; exact .owned (lent.bench.extra _ (.head _)))
    (by rw [width]; exact fun r mem => (lent.bench.clear _ (.head _) r mem).flip)
    (X86.Wire.stored_argument filled.stored (by omega)) (by rw [width]; exact short)
    (by change _ + S.kind.fee ≤ _; omega)
    (of_decide_eq_true rfl) (by decide) (legal := by omega) fun u run r11 lent => ?_
  have h := (h.abandon grant lent).forget (l' := [(0, 8, _)])
    (List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩)
  refine Served.block (Tag.leave h.held code even run r11) fun e ⟨run, e10, same⟩ => .done ?_
  rw [← same] at h
  exact (h.bench.weaken (more := H.charge n.width + S.kind.fee)
      (by change _ + (0 + S.kind.fee) ≤ _; omega)).finish line (by omega)
    ⟨run.pc, run.stack.trans (S.pop 208).symm, run.thread⟩ e10

end BtcLean.Impl.ISA.RV64.Wire
