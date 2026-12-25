import BtcLean.Impl.ISA.RV64.TxOutBorrow
import BtcLean.Impl.ISA.RV64.WireOutput
import BtcLean.Impl.ISA.RV64.WireSent

/-!
  # WriteTxOut on RV64

  WriteTxOut gets a buffer, defers its return and runs WriteTxOutBuf.

  Checked claims:
  * Every run from the entry appends the encoding of the output to the digest
    and returns a nil error. The caller sees no trace of the buffer, whether it
    came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.TxOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {row : Word}
  {d fee : Nat} {msg : List UInt8} {s : State}

/-- Every run of WriteTxOut from its entry appends the encoding of the output to
the digest and returns nil. -/
theorem txOut_run (line : Line p H S 40 msg s.mem) (asks : Asks S here s)
    (needs : Writers p lib H d fee S.I S.start) (deep : d + 344 ≤ S.depth)
    (ptr : s.regs 14 = row) (record : Span (fun x => p.readable x ∧ S.I x) row 32)
    (lined : row.toNat % 8 = 0)
    (script : Span (fun x => p.readable x ∧ S.I x) (readLE S.start (row + 8) 8)
      (TxRead.count S.start (row + 8)))
    (full : TxRead.count S.start (row + 8) ≤ (readLE S.start (row + 24) 8).toNat)
    (short : msg.length + TxRead.count S.start (row + 8) + 17 < 2 ^ 61)
    (room : H.charge 8 ≤ H.room s.mem) :
    Served p lib (Sent p H S 32 (H.charge 8) (msg ++ Codec.encode (TxRead.output S.start row)) s)
      s := by
  have code := needs.writers (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut) (by simp [writerTexts])
  have back := needs.writers (btcdRV64WriteTxOutDeferBase, btcdRV64WriteTxOutDefer)
    (by simp [writerTexts])
  have low : Line p H (S.push 160) 200 msg s.mem := line.push (by omega) rfl (by decide)
  have deep' : (S.push 160).depth = S.depth - 160 := rfl
  refine (borrow_run low ⟨asks.pc, asks.stack.trans (S.pop 160), asks.thread⟩ needs (by omega) rfl
    asks.table asks.digest ptr room).bind fun t ⟨b, run, t5, t6, grant, stand⟩ => ?_
  refine Served.block (store stand.held code run t5 t6) fun u ⟨run, u5, u6, u16, k⟩ => ?_
  have ⟨_, step⟩ := stand.bench.toLine.stores k.writes
  have grant := grant.later step.grown
  have stand := stand.turn k (by field_mem)
  refine Served.block (arm stand.held code run u5 u6 u16 needs.cell)
    fun v ⟨run, v5, v6, v16, k⟩ => ?_
  have ⟨_, step⟩ := stand.bench.toLine.stores k.writes
  have grant := grant.later step.grown
  have stand := stand.turn k (by field_mem)
  have ⟨lent, gap⟩ := stand.borrow grant low
  have bound : b.toNat % 8 = 0 := grant.1 rfl
  refine Served.block (body lent.held code run v5 v6 v16)
    fun w ⟨at_, w10, w11, w14, w15, w16, w17⟩ => ?_
  refine (output_run (S := (S.push 160).take b) (msg := msg)
    (by rw [at_.mem]; exact (lent.desk bound gap).pen.less (by decide))
    ⟨at_.run.pc, by rw [at_.link]; decide, at_.run.stack, at_.run.thread, w10, w11⟩ needs.calls
    (by change d + 184 ≤ S.depth - 160; omega) needs.code w14 w15 w16 w17 record lined script full
    short).bind fun x wrote => ?_
  have lent := lent.nest bound gap wrote at_.mem (of_decide_eq_true rfl) (by decide)
  have run : Runs (here + 198) (S.push 160).sp S.g x :=
    ⟨wrote.back.1.trans at_.link, wrote.back.2.1, wrote.back.2.2⟩
  refine Served.block (settle lent.held code run wrote.ok) fun y ⟨m, k, at_, y26⟩ => ?_
  have lent := lent.turn k (by field_mem)
  have field (q) (mem) := lent.held.kept.holds q mem
  refine (defer_run (S := (S.push 160).take b) (l := 88) (top := 200) Defer.send_output
    Defer.leave_output (by decide) (by rw [at_.mem]; exact lent.bench.toLine) at_.run.pc
    (by rw [at_.link]; decide) at_.run.stack at_.run.thread needs.pool
    (by change d + 48 ≤ S.depth - 160; omega) back needs.defer (needs.cell.mono fun _ h => h.2) y26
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
  have stand := (stand.restore grant gap lent gift).forget
    (l' := [(72, 8, 0), (0, 8, s.regs 1)]) (List.forall_mem_cons.mpr ⟨by field_mem,
      List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩⟩)
  refine Served.block (leave stand.held code asks.even ⟨zpc.trans at_.link, z2, z27⟩)
    fun q ⟨run, q10, qm⟩ => .done ⟨⟨run.pc, run.stack.trans (S.pop 160).symm, run.thread⟩, q10, ?_,
      ?_⟩
  · rw [qm]
    exact stand.bench.sink.stream
  rw [qm]
  exact (lift_zone (os := []) line.frame stand.bench.effect (by omega)).weaken (by omega)

end BtcLean.Impl.ISA.RV64.Wire.TxOut
