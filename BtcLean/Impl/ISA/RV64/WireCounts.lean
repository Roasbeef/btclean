import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputCount
import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputsStart
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputCount
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsStart
import BtcLean.Impl.ISA.RV64.WireInputs
import BtcLean.Impl.ISA.RV64.WireOutputs

/-!
  # The counts of the transaction serializer on RV64

  btcEncode writes the number of inputs before the input loop and the number
  of outputs before the output loop.

  Checked claims:
  * With the version written, a run reaches the input loop at position zero.
  * With all inputs written, a run reaches the output loop at position zero.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Sink)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {tx link : Word} {first m : Memory} {e : Nat} {s : State}

/-- Saving the count keeps the frame. -/
private theorem Hold.save {t : State} {v : Word} (h : Hold p H S link first tx msg s)
    (mem : t.mem = storeLE 8 s.mem (S.sp + 88) v) (stack : t.regs 2 = S.sp)
    (thread : t.regs 27 = S.g) :
    Hold p H S link first tx msg t ∧ readLE t.mem (S.sp + 88) 8 = v := by
  have frame : Scan.Framed s.mem t.mem S.sp 112 := by
    rw [mem]
    apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  refine ⟨⟨stack, thread, h.args.kept fun off w high fits => above frame (by omega) (by omega), ?_,
    h.desk.store (by rw [mem]; exact spill _ _ (by decide) _ .refl) ?_⟩, ?_⟩
  · refine Eq.trans ?_ h.flag
    rw [mem]
    simp (disch := decide) only [DisjointRead.read_field]
  · have base : readLE t.mem (S.sp + 0) 8 = readLE s.mem (S.sp + 0) 8 := by
      rw [mem]
      simp (disch := decide) only [DisjointRead.read_field]
    rwa [show S.sp + 0 = S.sp from BitVec.add_zero _] at base
  rw [mem]
  exact Scan.read_eight _ _ _

/-- A nested writer that starts from the held state gives another one. -/
private theorem Hold.nest {out : List UInt8} {u t : State} (h : Hold p H S link first tx msg s)
    (mem : u.mem = s.mem) (w : Wrote p H S 56 0 out u t) : Hold p H S link first tx out t := by
  have keep {off l : Nat} (high : 64 ≤ off) (fits : off + l ≤ 176) :=
    h.desk.keep w mem (off := off) (l := l) (by omega) fits
  exact ⟨w.back.2.1, w.back.2.2, h.args.kept fun off w high fits => keep (by omega) fits,
    (keep (off := 96) (l := 8) (by decide) (by decide)).trans h.flag, h.desk.nest w mem (by decide)⟩

/-- A field of the header can be read. -/
theorem Tx.field (h : Tx p S tx) (off : Nat) (fits : off + 8 ≤ 64) (even : off % 8 = 0) :
    DataAccess p.readable (tx + BitVec.ofNat 64 off) 8 ∧ Span S.I (tx + BitVec.ofNat 64 off) 8 := by
  have row := h.lined.header
  have part := h.spans.header.field off 8 fits
  refine ⟨⟨?_, part.mono fun _ h => h.1⟩, part.mono fun _ h => h.2⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A count as a register value. -/
private theorem count_word (base : Word) :
    readLE m (base + 8) 8 = word (TxRead.count m base) := by
  rw [TxRead.count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The input count leads to the input loop. -/
theorem input_count (hold : Hold p H S link first tx
      (msg ++ Codec.encode (TxRead.body S.start tx).version) s)
    (pc : s.pc = btcdRV64TxEncodeBodyBase + 234) (whole : Tx p S tx)
    (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 40 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (short : msg.length < 2 ^ 59) :
    Served p lib (AtInput p H S link first tx msg 0) s := by
  have own := code (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody) (by simp [bodies, texts])
  have loaded {m : Memory} {out : List UInt8} (h : Desk p H S 112 56 link first 0 out m) :=
    own.now h.pen.frame
  obtain ⟨write, read, even⟩ := hold.desk.area
  have len : DataAccess p.readable (tx + 16) 8 ∧ Span S.I (tx + 16) 8 :=
    whole.field 16 (by decide) (by decide)
  have tab : DataAccess p.readable (tx + 8) 8 ∧ Span S.I (tx + 8) 8 :=
    whole.field 8 (by decide) (by decide)
  have number : readLE S.start (tx + 16) 8 = word (TxRead.count S.start (tx + 8)) := by
    rw [← count_word, BitVec.add_assoc]
    rfl
  have call := serializerInputCount (r := s.regs) (sp := S.sp) (loaded hold.desk) own.1 read even
    hold.stack (by rw [hold.args.tx]; exact len.1)
  refine Served.block (from_pc pc call) fun t
    ⟨tpc, t1, t2, t27, t10, t11, _, t13, t14, t15, t16, tm⟩ => ?_
  rw [hold.args.tx, hold.desk.pen.frame.read len.2, number] at t13
  have four : (Codec.encode (TxRead.body S.start tx).version).length = 4 :=
    encodeBitVecLE_length 4 _
  refine (compact_run (S := S) (by rw [tm]; exact hold.desk.pen.less (by decide))
    ⟨tpc, by rw [t1]; decide, t2, t27.trans hold.thread, t10.trans hold.args.table,
      t11.trans hold.args.digest⟩ serves deep code t13
    (whole.inputs.trans (by decide)) (t14.trans hold.args.buffer)
    (t15.trans hold.args.len) (t16.trans hold.args.cap)
    (Sink.wide plain (by
      have few := CompactSize.encode_length_le (UInt64.ofNat (TxRead.count S.start (tx + 8)))
      simp only [List.length_append]
      omega))
    (by rw [Sink.free plain]; omega)).bind fun u wrote => ?_
  have wrote := wrote.free plain
  have hold := hold.nest tm wrote
  have go := serializerInputsStart (r := u.regs) (sp := S.sp) (loaded hold.desk) own.1 read even
    hold.stack (codeAway write own.1.2) write wrote.ok (by rw [hold.args.tx]; exact tab.1)
    (by rw [hold.args.tx]; exact len.1)
  refine Served.block (from_pc (wrote.back.1.trans t1) go) fun v
    ⟨vpc, v2, v27, v5, v7, v6, v8, vm⟩ => .done ⟨vpc, ?_⟩
  rw [hold.args.tx, hold.desk.pen.frame.read len.2, number] at v7 vm
  rw [hold.args.tx, hold.desk.pen.frame.read tab.2] at v6
  obtain ⟨held, saved⟩ := hold.save vm v2 (v27.trans hold.thread)
  have size : (TxRead.body S.start tx).inputs.val.length = TxRead.count S.start (tx + 8) :=
    TxRead.table_length
  rw [SerializerInputs.start, size, ← List.append_assoc]
  exact ⟨held, v5.trans hold.args.tx, v7, v6.trans (BitVec.add_zero _).symm, v8, saved⟩

/-- The output count leads to the output loop. -/
theorem output_count {n j : Nat} {table : Word} (loop : Loop p H S link first tx table n j
      (msg ++ SerializerInputs.bytes (TxRead.body S.start tx) (TxRead.count S.start (tx + 8))) s)
    (pc : s.pc = btcdRV64TxEncodeBodyBase + 362) (whole : Tx p S tx)
    (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 40 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (short : msg.length < 2 ^ 59) :
    Served p lib (AtOutput p H S link first tx msg 0) s := by
  have hold := loop.toHold
  have own := code (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody) (by simp [bodies, texts])
  have loaded {m : Memory} {out : List UInt8} (h : Desk p H S 112 56 link first 0 out m) :=
    own.now h.pen.frame
  obtain ⟨write, read, even⟩ := hold.desk.area
  have len : DataAccess p.readable (tx + 40) 8 ∧ Span S.I (tx + 40) 8 :=
    whole.field 40 (by decide) (by decide)
  have tab : DataAccess p.readable (tx + 32) 8 ∧ Span S.I (tx + 32) 8 :=
    whole.field 32 (by decide) (by decide)
  have number : readLE S.start (tx + 40) 8 = word (TxRead.count S.start (tx + 32)) := by
    rw [← count_word, BitVec.add_assoc]
    rfl
  have call := serializerOutputCount (r := s.regs) (sp := S.sp) (loaded hold.desk) own.1 read even
    hold.stack (by rw [loop.body]; exact len.1)
  refine Served.block (from_pc pc call) fun t
    ⟨tpc, t1, t2, t27, t10, t11, _, t13, t14, t15, t16, tm⟩ => ?_
  rw [loop.body, hold.desk.pen.frame.read len.2, number] at t13
  have prior := SerializerSize.inputs_prefix (body := TxRead.body S.start tx)
    (n := TxRead.count S.start (tx + 8))
  have total := whole.short
  refine (compact_run (S := S) (by rw [tm]; exact hold.desk.pen.less (by decide))
    ⟨tpc, by rw [t1]; decide, t2, t27.trans hold.thread, t10.trans hold.args.table,
      t11.trans hold.args.digest⟩ serves deep code t13
    (whole.outputs.trans (by decide)) (t14.trans hold.args.buffer)
    (t15.trans hold.args.len) (t16.trans hold.args.cap)
    (Sink.wide plain (by
      have few := CompactSize.encode_length_le (UInt64.ofNat (TxRead.count S.start (tx + 32)))
      simp only [List.length_append]
      omega))
    (by rw [Sink.free plain]; omega)).bind fun u wrote => ?_
  have wrote := wrote.free plain
  have hold := hold.nest tm wrote
  have go := serializerOutputsStart (r := u.regs) (sp := S.sp) (loaded hold.desk) own.1 read even
    hold.stack (codeAway write own.1.2) write wrote.ok (by rw [hold.args.tx]; exact tab.1)
    (by rw [hold.args.tx]; exact len.1)
  refine Served.block (from_pc (wrote.back.1.trans t1) go) fun v
    ⟨vpc, v2, v27, v5, v7, v6, v8, vm⟩ => .done ⟨vpc, ?_⟩
  rw [hold.args.tx, hold.desk.pen.frame.read len.2, number] at v7 vm
  rw [hold.args.tx, hold.desk.pen.frame.read tab.2] at v6
  obtain ⟨held, saved⟩ := hold.save vm v2 (v27.trans hold.thread)
  have size : (TxRead.body S.start tx).outputs.val.length = TxRead.count S.start (tx + 32) :=
    TxRead.table_length
  have every : (TxRead.body S.start tx).inputs.val.length = TxRead.count S.start (tx + 8) :=
    TxRead.table_length
  have joined : msg ++ SerializerOutputs.bytes (TxRead.body S.start tx) 0 =
      msg ++ SerializerInputs.bytes (TxRead.body S.start tx) (TxRead.count S.start (tx + 8)) ++
        CompactSize.encode (UInt64.ofNat (TxRead.count S.start (tx + 32))) := by
    have counted : Codec.encode (TxRead.body S.start tx).inputs =
        CompactSize.encode (UInt64.ofNat (TxRead.body S.start tx).inputs.val.length) ++
          encodeElems (TxRead.body S.start tx).inputs.val := rfl
    rw [SerializerOutputs.start, SerializerInputs.bytes, size, ← every, List.take_length, counted]
    simp only [List.append_assoc]
  rw [joined]
  exact ⟨held, v5.trans hold.args.tx, v7, v6.trans (BitVec.add_zero _).symm, v8, saved⟩

end BtcLean.Impl.ISA.RV64.Wire
