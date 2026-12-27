import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsBack
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsCall
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsTest
import BtcLean.Impl.ISA.RV64.WireLoop
import BtcLean.Impl.ISA.RV64.WireOutput
import BtcLean.Impl.ISA.RV64.WireTx
import BtcLean.Impl.ISA.Spend.SerializerSize

/-!
  # The output loop of the transaction serializer on RV64

  Checked claims:
  * One round appends the next output.
  * From any position, the loop reaches its exit with all outputs written.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Sink)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {tx link : Word} {first : Memory} {e n j : Nat} {s : State} {post : State → Prop}

/-- The state at the test of the output loop, at position `j`. -/
abbrev AtOutput (p : Permissions) (H : GoHeap) (S : Spot) (link : Word) (first : Memory)
    (tx : Word) (msg : List UInt8) (j : Nat) (s : State) : Prop :=
  s.pc = btcdRV64TxEncodeBodyBase + 430 ∧
    Loop p H S link first tx (readLE S.start (tx + 32) 8) (TxRead.count S.start (tx + 32)) j
      (msg ++ SerializerOutputs.bytes (TxRead.body S.start tx) j) s

/-- The number of outputs is small. -/
theorem Tx.outputs (h : Tx p S tx) : TxRead.count S.start (tx + 32) < 2 ^ 32 := by
  have few := SerializerSize.outputs (body := TxRead.body S.start tx)
  rw [show (TxRead.body S.start tx).outputs.val.length = _ from TxRead.table_length] at few
  exact few.trans_lt h.short

/-- One round of the output loop appends the next output. -/
theorem output_step (at_ : AtOutput p H S link first tx msg j s) (whole : Tx p S tx)
    (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 184 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (lt : j < TxRead.count S.start (tx + 32))
    (short : msg.length < 2 ^ 59) :
    Served p lib (AtOutput p H S link first tx msg (j + 1)) s := by
  obtain ⟨pc, loop⟩ := at_
  have own := code (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody) (by simp [bodies, texts])
  have loaded {m : Memory} {out : List UInt8} (h : Desk p H S 112 56 link first 0 out m) :=
    own.now h.pen.frame
  have few := whole.outputs
  have size : (TxRead.body S.start tx).outputs.val.length = TxRead.count S.start (tx + 32) :=
    TxRead.table_length
  have active : j < (TxRead.body S.start tx).outputs.val.length := size ▸ lt
  have test := serializerOutputsTest (r := s.regs) (loaded loop.desk) own.1
  refine Served.block (from_pc pc test) fun t ⟨tpc, tr, tm⟩ => ?_
  rw [loop.index, loop.count, ite_eq_left ((small_lt (by omega) few).mpr lt)] at tpc
  obtain ⟨write, read, even⟩ := loop.desk.area
  have save := serializerOutputsSave (r := t.regs) (sp := S.sp) (loaded (tm.symm ▸ loop.desk)) own.1
    even (by rw [tr]; exact loop.stack) (codeAway write own.1.2) write
  refine Served.block (from_pc tpc save) fun u ⟨upc, ur, um⟩ => ?_
  rw [tr, tm, loop.index, loop.entry] at um
  obtain ⟨desk, args, k88, k96, k80, k104⟩ := loop.save um
  have regs := ur.trans tr
  have at_row := whole.spans.outs.field (8 * j) 8 (by omega)
  have row_lined := whole.lined.output j lt
  have head := whole.spans.header.field 0 4 (by decide)
  rw [BitVec.add_zero] at head
  have slot : readLE u.mem (readLE S.start (tx + 32) 8 + word (8 * j)) 8 =
      TxRead.entry S.start (tx + 32) j := desk.pen.frame.read (at_row.mono fun _ h => h.2)
  have call := serializerOutputsCall (r := u.regs) (sp := S.sp) (loaded desk) own.1 read even
    (by rw [regs]; exact loop.stack)
    (by
      rw [regs, loop.entry]
      have := whole.lined.outs
      refine ⟨?_, at_row.mono fun _ h => h.1⟩
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega)
    (by
      rw [regs, loop.body]
      have := whole.lined.header
      exact ⟨by omega, head.mono fun _ h => h.1⟩)
  refine Served.block (from_pc upc call) fun v
    ⟨vpc, v1, v2, v27, v10, v11, _, _, v14, v15, v16, v17, vm⟩ => ?_
  rw [regs, loop.entry, slot] at v14
  have item : (TxRead.body S.start tx).outputs.val[j] =
      TxRead.output S.start (TxRead.entry S.start (tx + 32) j) := TxRead.table_get active
  have lock := SerializerSize.lock active
  rw [item] at lock
  have width :
      (TxRead.output S.start (TxRead.entry S.start (tx + 32) j)).scriptPubKey.code.val.length =
        TxRead.count S.start (TxRead.entry S.start (tx + 32) j + 8) := List.length_ofFn
  have prior := SerializerSize.outputs_prefix (body := TxRead.body S.start tx) (n := j)
  have total := whole.short
  refine (output_run (S := S) (msg := msg ++ SerializerOutputs.bytes (TxRead.body S.start tx) j)
    (by rw [vm]; exact desk.pen.less (by decide))
    ⟨vpc, by rw [v1]; decide, v2, by rw [v27, regs]; exact loop.thread, v10.trans args.table,
      v11.trans args.digest⟩ serves deep code v14 (v15.trans args.buffer) (v16.trans args.len)
    (v17.trans args.cap) (whole.spans.output j lt) row_lined (whole.spans.lock j lt)
    (whole.full.lock j lt)
    (Sink.wide plain (by
      have most := SerializerSize.outputs_prefix (body := TxRead.body S.start tx) (n := j + 1)
      rw [SerializerOutputs.step active, List.length_append, item] at most
      simp only [List.length_append]
      omega))
    (by rw [Sink.free plain]; omega)).bind fun w wrote => ?_
  have wrote := wrote.free plain
  have keep {off l : Nat} (high : 64 ≤ off) (fits : off + l ≤ 176) :=
    desk.keep wrote vm (off := off) (l := l) (by omega) fits
  have args := args.kept fun off w high fits => keep (by omega) fits
  have k88 : readLE w.mem (S.sp + 88) 8 = _ := (keep (by decide) (by decide)).trans k88
  have k96 : readLE w.mem (S.sp + 96) 8 = _ := (keep (by decide) (by decide)).trans k96
  have k80 : readLE w.mem (S.sp + 80) 8 = _ := (keep (by decide) (by decide)).trans k80
  have k104 : readLE w.mem (S.sp + 104) 8 = _ := (keep (by decide) (by decide)).trans k104
  have desk := desk.nest wrote vm (by decide)
  have back := serializerOutputsBack (r := w.regs) (sp := S.sp) (loaded desk) own.1 read even
    wrote.back.2.1 wrote.ok
  refine Served.block (from_pc (wrote.back.1.trans v1) back) fun x
    ⟨xpc, x2, x27, x5, x7, x6, x8, xm⟩ => .done ⟨xpc, ?_⟩
  rw [List.append_assoc, ← item, ← SerializerOutputs.step active] at desk
  exact {
    stack := x2
    thread := x27.trans wrote.back.2.2
    body := x5.trans args.tx
    count := x7.trans k88
    entry := by rw [x6, k104, next_entry]
    index := by rw [x8, k80, next_index]
    args := by rw [xm]; exact args
    saved := by rw [xm]; exact k88
    flag := by rw [xm]; exact k96
    desk := by rw [xm]; exact desk }

/-- From any position the loop writes all remaining outputs. -/
theorem outputs_run {j : Nat} {s : State} (at_ : AtOutput p H S link first tx msg j s)
    (whole : Tx p S tx) (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 184 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (le : j ≤ TxRead.count S.start (tx + 32))
    (short : msg.length < 2 ^ 59)
    (next : ∀ t, t.pc = btcdRV64TxEncodeBodyBase + 476 →
      Loop p H S link first tx (readLE S.start (tx + 32) 8) (TxRead.count S.start (tx + 32))
        (TxRead.count S.start (tx + 32)) (msg ++
          SerializerOutputs.bytes (TxRead.body S.start tx) (TxRead.count S.start (tx + 32))) t →
      Served p lib post t) : Served p lib post s := by
  by_cases lt : j < TxRead.count S.start (tx + 32)
  · exact (output_step at_ whole serves plain deep code lt short).bind fun t again =>
      outputs_run again whole serves plain deep code lt short next
  obtain rfl : j = TxRead.count S.start (tx + 32) := by omega
  obtain ⟨pc, loop⟩ := at_
  have own := code (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody) (by simp [bodies, texts])
  have test := serializerOutputsTest (r := s.regs) (own.now loop.desk.pen.frame) own.1
  refine Served.block (from_pc pc test) fun t ⟨tpc, tr, tm⟩ => ?_
  rw [loop.index, loop.count, ite_eq_right (lt_irrefl _)] at tpc
  exact next t tpc (loop.moved tr tm)
termination_by TxRead.count S.start (tx + 32) - j
decreasing_by omega

end BtcLean.Impl.ISA.RV64.Wire
