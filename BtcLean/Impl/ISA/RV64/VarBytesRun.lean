import BtcLean.Impl.ISA.RV64.VarBytesBorrow
import BtcLean.Impl.ISA.RV64.WireBytes
import BtcLean.Impl.ISA.RV64.WireSent

/-!
  # WriteVarBytes on RV64

  WriteVarBytes gets a buffer, defers its return and runs WriteVarBytesBuf.

  Checked claims:
  * Every run from the entry appends the length and the bytes of the slice to
    the digest and returns a nil error. The caller sees no trace of the buffer,
    whether it came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.VarBytes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {src : Word}
  {d : Nat} {msg input : List UInt8} {s : State}

/-- Every run of WriteVarBytes from its entry appends the length and the bytes of
the slice to the writer and returns nil. -/
theorem varBytes_run (line : Line p H S 56 msg s.mem) (asks : Asks S here s)
    (needs : Writers p lib H d S.I S.start) (serves : S.Serves p lib H d)
    (deep : d + 344 ≤ S.depth)
    (ptr : s.regs 13 = src) (size : s.regs 14 = word input.length)
    (enough : input.length ≤ (s.regs 15).toNat)
    (read : Span p.readable src input.length) (fixed : Span S.I src input.length)
    (bytes : ShaReply.argument S.start src (word input.length) = input)
    (legal : (s.regs 15).toNat < 2 ^ 63)
    (short : S.kind.Fits (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input).length)
    (room : H.charge 8 + 3 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Sent p H S 48 (H.charge 8 + 3 * S.kind.fee)
      (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input) s) s := by
  have small : input.length < 2 ^ 64 := by omega
  have code := needs.writers (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes)
    (by simp [writerTexts])
  have back := needs.writers (btcdRV64WriteVarBytesDeferBase, btcdRV64WriteVarBytesDefer)
    (by simp [writerTexts])
  have low : Line p H (S.push 176) 232 msg s.mem := line.push (by omega) rfl (by decide)
  have deep' : (S.push 176).depth = S.depth - 176 := rfl
  refine (borrow_run low ⟨asks.pc, asks.stack.trans (S.pop 176), asks.thread⟩ needs (by omega) rfl
    (a := ⟨S.tab, S.d, src, input.length, s.regs 15⟩) ⟨asks.table, asks.digest, ptr, size, rfl⟩
    (by omega)).bind fun t ⟨b, run, t5, t6, grant, same, stand⟩ => ?_
  refine Served.block (store stand.held code run t5 t6) fun u ⟨run, u5, u6, u17, k⟩ => ?_
  have ⟨_, step, _⟩ := stand.bench.toLine.stores k.writes
  have same := (stand.steady k).trans same
  have grant := grant.later step.grown
  have stand := stand.turn k (by field_mem)
  refine Served.block (arm stand.held code run u5 u6 u17 needs.cell)
    fun v ⟨run, v5, v6, v17, k⟩ => ?_
  have ⟨_, step, _⟩ := stand.bench.toLine.stores k.writes
  have same := (stand.steady k).trans same
  have grant := grant.later step.grown
  have stand := stand.turn k (by field_mem)
  have lent := stand.borrow grant low same
  have cash := stand.bench.effect.grown.room
  have bound : b.toNat % 8 = 0 := grant.1 rfl
  refine Served.block (body lent.held code run v5 v6 v17)
    fun w ⟨at_, ⟨w10, w11, w13, w14, w15⟩, w16, w17, w8⟩ => ?_
  refine (bytes_run (S := (S.push 176).take b) (msg := msg)
    (by rw [at_.mem]; exact (lent.desk bound).pen.less (by decide))
    ⟨at_.run.pc, by rw [at_.link]; decide, at_.run.stack, at_.run.thread, w10, w11⟩ serves
    (by change d + 104 ≤ S.depth - 176; omega) needs.code w13 w14 (w15 ▸ enough) w16 w17 w8 read
    fixed bytes (w15.symm ▸ legal) short (by rw [at_.mem]; change 3 * S.kind.fee ≤ _; omega)).bind
    fun x wrote => ?_
  have lent := lent.nest bound wrote at_.mem (of_decide_eq_true rfl) (by decide)
  have run : Runs (here + 206) (S.push 176).sp S.g x :=
    ⟨wrote.back.1.trans at_.link, wrote.back.2.1, wrote.back.2.2⟩
  refine Served.block (settle lent.held code run wrote.ok) fun y ⟨m, k, at_, y26⟩ => ?_
  have lent := lent.turn k (by field_mem)
  have field (q) (mem) := lent.held.kept.holds q mem
  refine (defer_run (S := (S.push 176).take b) (l := 104) (top := 232) Defer.send_bytes
    Defer.leave_bytes (by decide) (by rw [at_.mem]; exact lent.bench.toLine) at_.run.pc
    (by rw [at_.link]; decide) at_.run.stack at_.run.thread needs.pool
    (by change d + 48 ≤ S.depth - 176; omega) back needs.defer (needs.cell.mono fun _ h => h.2) y26
    ⟨by decide, by decide, by decide⟩
    (by
      rw [at_.mem]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
      · exact field (112, 8, _) (by field_mem)
      · exact field (120, 8, _) (by field_mem)
      · exact field (128, 8, 8) (by field_mem)
      exact field (136, 8, 8) (by field_mem))
    (by rw [at_.mem]; exact lent.bench.extra _ (.head _)) bound).bind
    fun z ⟨zpc, z2, z27, gift⟩ => ?_
  rw [at_.mem] at gift
  have stand := (stand.restore grant lent gift).forget
    (l' := [(88, 8, 0), (0, 8, s.regs 1)]) (List.forall_mem_cons.mpr ⟨by field_mem,
      List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩⟩)
  refine Served.block (leave stand.held code asks.even ⟨zpc.trans at_.link, z2, z27⟩)
    fun q ⟨run, q10, qm⟩ => .done ((Bench.finish line (qm ▸ stand.bench) (by omega)
      ⟨run.pc, run.stack.trans (S.pop 176).symm, run.thread⟩ q10).weaken (by
        change H.charge 8 + (0 + 3 * S.kind.fee) ≤ _
        omega))

end BtcLean.Impl.ISA.RV64.Wire.VarBytes
