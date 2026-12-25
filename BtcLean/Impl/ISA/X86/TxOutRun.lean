import BtcLean.Impl.ISA.X86.TxOutBorrow

/-!
  # WriteTxOut on x86-64

  WriteTxOut gets a buffer, defers its return and runs WriteTxOutBuf.

  Checked claims:
  * Every run from the entry appends the encoding of the output to the digest
    and returns a nil error. The caller sees no trace of the buffer, whether it
    came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.X86.Wire.TxOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {tab digest row : Word}
  {depth d fee : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of WriteTxOut from its entry appends the encoding of the output to
the digest and returns nil. -/
theorem txOut_run (enter : GoEnter p H depth 40 here btcdAMD64WriteTxOut I start s)
    (needs : Writers p lib H d fee I start) (deep : 376 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 40⟩ I (.bare tab digest) msg s.mem)
    (args : Args row tab digest s) (record : Span (fun x => p.readable x ∧ I x) row 32)
    (script : Span (fun x => p.readable x ∧ I x) (readLE start (row + 8) 8)
      (TxRead.count start (row + 8)))
    (full : TxRead.count start (row + 8) ≤ (readLE start (row + 24) 8).toNat)
    (short : msg.length + TxRead.count start (row + 8) + 17 < 2 ^ 61)
    (room : H.charge 8 ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab digest) 32 (H.charge 8)
      (msg ++ Codec.encode (TxRead.output start row)) s) s := by
  have user := needs.user
  have code := needs.writers (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut) (by simp [writerTexts])
  have back := needs.writers (btcdAMD64WriteTxOutDeferBase, btcdAMD64WriteTxOutDefer)
    (by simp [writerTexts])
  have send := needs.outer (btcdAMD64SelectSendBase, btcdAMD64SelectSend) (by simp [lendTexts])
  have main := needs.code (btcdAMD64WriteTxOutBufBase, btcdAMD64WriteTxOutBuf) (by simp [texts])
  have some' : 8 ≤ 216 + d := by omega
  have calls : 8 + (208 + d) ≤ 216 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := layout) (d := 216 + d) enter desk
    (show 160 + (216 + d) ≤ depth by omega) (by decide)
  have base := bench.kept.frame
  have sink := bench.desk.sink.toGoOwned
  refine (borrow_run bench run needs (by omega) args room).bind
    fun t ⟨b, run, t2, t11, new, bench⟩ => ?_
  refine Served.block (store bench.kept code user run t2 t11)
    fun u ⟨run, u2, u11, k⟩ => ?_
  have new := new.after k.effect.grown
  have bench := bench.turn k
  refine Served.block (arm bench.kept code user run u2 u11 needs.cell)
    fun v ⟨run, v2, v11, k⟩ => ?_
  have new := new.after k.effect.grown
  have bench := bench.turn k
  have lent := bench.borrow new (sink.miss new.free) base
  refine Served.block (body (w := .lent tab digest b 8) lent.kept code user some' run v2
    v11) fun w ⟨at_, args⟩ => ?_
  refine (output_run (at_.enter lent.kept.frame main calls (by decide) (by decide)) needs.toNeeds
    le_rfl (lent.lend at_ calls (by decide)) (.head _) args record script full short).bind
    fun x wrote => ?_
  have lent := lent.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (settle user lent.kept code some' (at_.back wrote.1) wrote.2.1)
    fun y ⟨m, k, at_, y2⟩ => ?_
  have lent := lent.turn k
  have own := lent.desk.objects _ (.head _)
  have inner := lent.kept.entered at_ some'
  have field (q) (mem) := inner.holds q mem
  refine (defer_run Defer.send_output Defer.leave_output (by decide)
    (at_.enter lent.kept.frame back calls (by decide) (by decide)) user needs.pool (by omega)
    back send (needs.cell.mono fun _ h => h.2)
    (by rw [y2]; exact inner.lot at_ calls (by decide) (by decide))
    (by
      rw [y2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
      · exact field (88, 8, _) (by field_mem)
      · exact field (96, 8, _) (by field_mem)
      · exact field (104, 8, 8) (by field_mem)
      exact field (112, 8, 8) (by field_mem))
    (at_.owned lent.kept.frame calls (by decide) own)).bind fun z ⟨ret, gift⟩ => ?_
  have gift := at_.gift lent.kept.frame some' gift (qs := []) fun _ mem => by cases mem
  have bench := bench.restore new lent gift
  refine Served.block (leave (bench.forget (l' := [(64, 8, 0), (160, 8, _)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_nil _⟩⟩)).kept code user enter.canonical (at_.back ret))
    fun q ⟨run, q0, qm⟩ => .done (close (qm ▸ bench.weaken ?_) run q0)
  omega

end BtcLean.Impl.ISA.X86.Wire.TxOut
