import BtcLean.Impl.ISA.RV64.WireAsks
import BtcLean.Impl.ISA.RV64.WireSent
import BtcLean.Impl.ISA.RV64.WireWrapBorrow

/-!
  # WriteTxOut and WriteOutPoint from entry to return on RV64

  A wrapper gets a buffer, defers its return and runs the function that writes
  the record.

  Checked claims:
  * If every run of the inner function appends some bytes to its writer, then
    every run of the wrapper appends them too and returns a nil error. The caller
    sees no trace of the buffer, whether it came from the pool or from the
    allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot}
  {here defer callee row : Word} {text back : Array (BitVec 8)} {d fee : Nat}
  {msg bytes : List UInt8} {s : State}

/-- Every run of a wrapper from its entry appends the bytes that the inner
function appends. -/
theorem wrap_run (blocks : Blocks here text defer callee) (sends : Defer.Sends defer back)
    (leaves : Defer.Leaves defer back) (site : defer + 52 &&& ~~~1 = defer + 52)
    (line : Line p H S 40 msg s.mem) (asks : Asks S here s) (needs : Writers p lib H d S.I S.start)
    (code : Linked p S.I S.start (here, text)) (last : Linked p S.I S.start (defer, back))
    (deep : d + 208 ≤ S.depth) (ptr : s.regs 14 = row) (room : H.charge 8 + fee ≤ H.room s.mem)
    (runs : ∀ b u, Pen p H ((S.push 160).take b) 64 msg u.mem →
      Asks ((S.push 160).take b) callee u → u.regs 14 = row → u.regs 15 = b → u.regs 16 = 8 →
      u.regs 17 = 8 → fee ≤ H.room u.mem →
      Served p lib (Wrote p H ((S.push 160).take b) 56 fee (msg ++ bytes) u) u) :
    Served p lib (Sent p H S 32 (H.charge 8 + fee) (msg ++ bytes) s) s := by
  have low : Line p H (S.push 160) 200 msg s.mem := line.push (by omega) rfl (by decide)
  have deep' : (S.push 160).depth = S.depth - 160 := rfl
  refine (borrow_run blocks low ⟨asks.pc, asks.stack.trans (S.pop 160), asks.thread⟩ needs code
      (by omega) rfl
    asks.table asks.digest ptr (by omega)).bind fun t ⟨b, run, t5, t6, grant, same, stand⟩ => ?_
  refine Served.block (blocks.store stand.held code run t5 t6) fun u ⟨run, u5, u6, u16, k⟩ => ?_
  have ⟨_, step, _⟩ := stand.bench.toLine.stores k.writes
  have grant := grant.later step.grown
  have same := (stand.steady k).trans same
  have stand := stand.turn k (by field_mem)
  refine Served.block (blocks.arm stand.held code run u5 u6 u16 needs.cell)
    fun v ⟨run, v5, v6, v16, k⟩ => ?_
  have ⟨_, step, _⟩ := stand.bench.toLine.stores k.writes
  have grant := grant.later step.grown
  have same := (stand.steady k).trans same
  have stand := stand.turn k (by field_mem)
  have lent := stand.borrow grant low same
  have bound : b.toNat % 8 = 0 := grant.1 rfl
  refine Served.block (blocks.body lent.held code run v5 v6 v16)
    fun w ⟨at_, w10, w11, w14, w15, w16, w17⟩ => ?_
  refine (runs b w (by rw [at_.mem]; exact (lent.desk bound).pen.less (by decide))
    ⟨at_.run.pc, by rw [at_.link]; exact blocks.even 198 (by decide), at_.run.stack, at_.run.thread,
      w10, w11⟩ w14 w15 w16 w17 (by
        rw [at_.mem]
        exact stand.bench.room (by omega))).bind fun x wrote => ?_
  have lent := lent.nest bound wrote at_.mem (of_decide_eq_true rfl) (by decide)
  have run : Runs (here + 198) (S.push 160).sp S.g x :=
    ⟨wrote.back.1.trans at_.link, wrote.back.2.1, wrote.back.2.2⟩
  refine Served.block (blocks.settle lent.held code run wrote.ok) fun y ⟨m, k, at_, y26⟩ => ?_
  have lent := lent.turn k (by field_mem)
  have field (q) (mem) := lent.held.kept.holds q mem
  refine (defer_run (S := (S.push 160).take b) (l := 88) (top := 200) sends
    leaves site (by rw [at_.mem]; exact lent.bench.toLine) at_.run.pc
    (by rw [at_.link]; exact blocks.even 216 (by decide)) at_.run.stack at_.run.thread needs.pool
    (by change d + 48 ≤ S.depth - 160; omega) last needs.defer (needs.cell.mono fun _ h => h.2) y26
    ⟨by decide, by decide, by decide⟩
    (by
      rw [at_.mem]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
      · exact field (96, 8, _) (by field_mem)
      · exact field (104, 8, _) (by field_mem)
      · exact field (112, 8, 8) (by field_mem)
      exact field (120, 8, 8) (by field_mem))
    (by rw [at_.mem]; exact lent.bench.extra _ (.head _)) bound).bind
    fun z ⟨zpc, z2, z27, gift⟩ => ?_
  rw [at_.mem] at gift
  have stand := (stand.restore grant lent gift).forget
    (l' := [(72, 8, 0), (0, 8, s.regs 1)]) (List.forall_mem_cons.mpr ⟨by field_mem,
      List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩⟩)
  refine Served.block (blocks.leave stand.held code asks.even ⟨zpc.trans at_.link, z2, z27⟩)
    fun q ⟨run, q10, qm⟩ => .done ?_
  rw [← qm] at stand
  exact (stand.bench.weaken (by omega)).finish line (by omega)
    ⟨run.pc, run.stack.trans (S.pop 160).symm, run.thread⟩ q10

end BtcLean.Impl.ISA.RV64.Wire.Wrap
