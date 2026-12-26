import BtcLean.Impl.ISA.X86.WireBorrow

/-!
  # BtcEncode on x86-64

  MsgTx.BtcEncode gets a buffer, defers its return, and runs the serializer.

  Checked claims:
  * Every run from the entry appends the stripped serialization of the
    transaction to the digest and returns a nil error. The caller sees no
    trace of the buffer, whether it came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {tab digest tx : Word}
  {depth d fee : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of BtcEncode from its entry appends the stripped serialization of
the transaction to the digest and returns nil. -/
theorem encode_run (enter : GoEnter p H depth 40 Encode.here btcdAMD64TxEncode I start s)
    (needs : Lends p lib H d fee I start) (deep : 504 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 40⟩ I (.bare tab digest) msg s.mem)
    (args : Encode.Args tx tab digest s) (whole : Tx p I start tx) (short : msg.length < 2 ^ 59)
    (room : H.charge 8 ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab digest) 32 (H.charge 8)
      (msg ++ Codec.encode (TxRead.body start tx)) s) s := by
  have user := needs.user
  have code := needs.outer (btcdAMD64TxEncodeBase, btcdAMD64TxEncode) (by simp [lendTexts])
  have back := needs.outer (btcdAMD64TxEncodeDeferBase, btcdAMD64TxEncodeDefer)
    (by simp [lendTexts])
  have send := needs.outer (btcdAMD64SelectSendBase, btcdAMD64SelectSend) (by simp [lendTexts])
  have main := needs.code (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody) (by simp [texts])
  have some' : 8 ≤ 344 + d := by omega
  have calls : 8 + (336 + d) ≤ 344 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Encode.layout) (d := 344 + d) enter desk
    (show 160 + (344 + d) ≤ depth by omega) (by decide)
  have base := bench.kept.frame
  have sink := bench.desk.sink.toGoOwned
  refine (borrow_run bench run needs (by omega) args room).bind
    fun t ⟨b, run, t2, t11, new, bench⟩ => ?_
  refine Served.block (Encode.store bench.kept code user run t2 t11)
    fun u ⟨run, u2, u11, k⟩ => ?_
  have new := new.after k.effect.grown
  have bench := bench.turn k
  refine Served.block (Encode.arm bench.kept code user run u2 u11 needs.cell)
    fun v ⟨run, v2, v11, k⟩ => ?_
  have new := new.after k.effect.grown
  have bench := bench.turn k
  have lent := bench.borrow new
    (List.forall_mem_singleton.mpr (sink.miss new.free)) base
  refine Served.block (Encode.body (w := .lent tab digest b 8) lent.kept code user some' run v2
    v11) fun w ⟨at_, args⟩ => ?_
  refine (body_run (at_.enter lent.kept.frame main calls (by decide) (by decide)) needs.toNeeds rfl
    le_rfl (lent.lend at_ calls (by decide)) (.head _) args whole short).bind fun x wrote => ?_
  have lent := lent.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (Encode.settle user lent.kept code some' (at_.back wrote.1) wrote.2.1)
    fun y ⟨m, k, at_, y2⟩ => ?_
  have lent := lent.turn k
  have own := lent.desk.objects _ (.head _)
  have inner := lent.kept.entered at_ some'
  have field (q) (mem) := inner.holds q mem
  refine (defer_run Defer.send_encode Defer.leave_encode (by decide)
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
  have bench := bench.restore new trivial lent gift
  refine Served.block (Encode.leave (bench.forget (l' := [(64, 8, 0), (160, 8, _)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_nil _⟩⟩)).kept code user enter.canonical (at_.back ret))
    fun q ⟨run, q0, qm⟩ => .done (close (qm ▸ bench.weaken ?_) run q0)
  omega

end BtcLean.Impl.ISA.X86.Wire
