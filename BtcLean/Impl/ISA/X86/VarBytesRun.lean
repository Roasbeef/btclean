import BtcLean.Impl.ISA.X86.VarBytesBorrow

/-!
  # WriteVarBytes on x86-64

  WriteVarBytes gets a buffer, defers its return and runs WriteVarBytesBuf.

  Checked claims:
  * Every run from the entry appends the length and the bytes of the slice
    to the digest and returns a nil error. The caller sees no trace of the buffer, whether it
    came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.X86.Wire.VarBytes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : Input} {depth d fee : Nat}
  {I : Word → Prop} {start : Memory} {msg input : List UInt8} {s : State}

/-- Every run of WriteVarBytes from its entry appends the length and the bytes of
the slice to the digest and returns nil. -/
theorem varBytes_run (enter : GoEnter p H depth 56 here btcdAMD64WriteVarBytes I start s)
    (needs : Writers p lib H d fee I start) (deep : 304 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 56⟩ I (.bare a.tab a.digest) msg s.mem)
    (args : a.Args s) (size : a.n = input.length) (enough : input.length ≤ a.cap.toNat)
    (read : Span p.readable a.src input.length) (fixed : Span I a.src input.length)
    (bytes : ShaReply.argument start a.src (word input.length) = input)
    (short : msg.length + input.length + 9 < 2 ^ 61) (room : H.charge 8 ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare a.tab a.digest) 48 (H.charge 8)
      (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input) s) s := by
  have user := needs.user
  have code := needs.writers (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes)
    (by simp [writerTexts])
  have back := needs.writers (btcdAMD64WriteVarBytesDeferBase, btcdAMD64WriteVarBytesDefer)
    (by simp [writerTexts])
  have send := needs.outer (btcdAMD64SelectSendBase, btcdAMD64SelectSend) (by simp [lendTexts])
  have main := needs.code (btcdAMD64WriteVarBytesBufBase, btcdAMD64WriteVarBytesBuf)
    (by simp [texts])
  have some' : 8 ≤ 128 + d := by omega
  have calls : 8 + (120 + d) ≤ 128 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := layout) (d := 128 + d) enter desk
    (show 176 + (128 + d) ≤ depth by omega) (by decide)
  have base := bench.kept.frame
  have sink := bench.desk.sink.toGoOwned
  refine (borrow_run bench run needs (by omega) args room).bind
    fun t ⟨b, run, t2, t12, new, bench⟩ => ?_
  refine Served.block (store bench.kept code user run t2 t12)
    fun u ⟨run, u2, u12, k⟩ => ?_
  have new := new.after k.effect.grown
  have bench := bench.turn k
  refine Served.block (arm bench.kept code user run u2 u12 needs.cell)
    fun v ⟨run, v2, v12, k⟩ => ?_
  have new := new.after k.effect.grown
  have bench := bench.turn k
  have lent := bench.borrow new (sink.miss new.free) base
  refine Served.block (body lent.kept code user some' run v2
    v12) fun w ⟨at_, args⟩ => ?_
  refine (bytes_run (at_.enter lent.kept.frame main calls (by decide) (by decide)) needs.toNeeds
    le_rfl (lent.lend at_ calls (by decide)) (.head _) (size ▸ args) enough read fixed bytes
    short).bind fun x wrote => ?_
  have lent := lent.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (settle user lent.kept code some' (at_.back wrote.1) wrote.2.1)
    fun y ⟨m, k, at_, y2⟩ => ?_
  have lent := lent.turn k
  have own := lent.desk.objects _ (.head _)
  have inner := lent.kept.entered at_ some'
  have field (q) (mem) := inner.holds q mem
  refine (defer_run Defer.send_bytes Defer.leave_bytes (by decide)
    (at_.enter lent.kept.frame back calls (by decide) (by decide)) user needs.pool (by omega)
    back send (needs.cell.mono fun _ h => h.2)
    (by rw [y2]; exact inner.lot at_ calls (by decide) (by decide))
    (by
      rw [y2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
      · exact field (104, 8, _) (by field_mem)
      · exact field (112, 8, _) (by field_mem)
      · exact field (120, 8, 8) (by field_mem)
      exact field (128, 8, 8) (by field_mem))
    (at_.owned lent.kept.frame calls (by decide) own)).bind fun z ⟨ret, gift⟩ => ?_
  have gift := at_.gift lent.kept.frame some' gift (qs := []) fun _ mem => by cases mem
  have bench := bench.restore new lent gift
  refine Served.block (leave (bench.forget (l' := [(80, 8, 0), (176, 8, _)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_nil _⟩⟩)).kept code user enter.canonical (at_.back ret))
    fun q ⟨run, q0, qm⟩ => .done (close (qm ▸ bench.weaken ?_) run q0)
  omega

end BtcLean.Impl.ISA.X86.Wire.VarBytes
