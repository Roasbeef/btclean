import BtcLean.Impl.ISA.RV64.ExecuteWireLockBytes
import BtcLean.Impl.ISA.RV64.ExecuteWireLockCall
import BtcLean.Impl.ISA.RV64.ExecuteWireLockReturn
import BtcLean.Impl.ISA.RV64.WireCounts
import BtcLean.Impl.ISA.RV64.WireVersion

/-!
  # The transaction serializer on RV64

  btcEncode writes a transaction without witness data to a SHA-256 digest.

  Checked claims:
  * Every run from the entry appends the stripped serialization of the
    transaction and returns a nil error. The numbers of inputs and outputs and
    the scripts are arbitrary.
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
  {tx : Word} {first m : Memory} {e : Nat} {s : State}

/-- After the last output, a run writes the lock time and returns. -/
private theorem lock_run {n j : Nat} {table : Word} {o : State}
    (pen : Pen p H S 64 msg o.mem) (deep : e + 296 ≤ S.depth)
    (loop : Loop p H (S.push 112) (o.regs 1) o.mem tx table n j
      (msg ++ SerializerOutputs.bytes (TxRead.body S.start tx) (TxRead.count S.start (tx + 32))) s)
    (pc : s.pc = btcdRV64TxEncodeBodyBase + 476) (back : o.regs 1 &&& ~~~1 = o.regs 1)
    (whole : Tx p S tx) (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (code : ∀ t ∈ bodies, Linked p S.I S.start t) (short : msg.length < 2 ^ 59) :
    Served p lib (Wrote p H S 56 0 (msg ++ Codec.encode (TxRead.body S.start tx)) o) s := by
  have own := code (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody) (by simp [bodies, texts])
  have fee := Sink.free plain
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 112) 112 56 (o.regs 1) o.mem c out m) := own.now h.pen.frame
  obtain ⟨write, read, even⟩ := loop.desk.area
  have head := whole.lined.header
  have field : Span (fun x => p.readable x ∧ S.I x) (tx + 56) 4 :=
    whole.spans.header.field 56 4 (by decide)
  have near : DisjointRead S.b 4 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size :=
    fun i hi => Nat.le_trans (by decide) (codeAway pen.buf.write own.1.2 i (by omega))
  have number : (readLE s.mem (s.regs 5 + 56) 4).truncate 32 =
      (TxRead.body S.start tx).lockTime.toBitVec := by
    rw [loop.body, loop.desk.pen.frame.read (field.mono fun _ h => h.2)]
    exact low_word _ _
  have put := wireLockBytes (r := s.regs) (sp := (S.push 112).sp) (ptr := S.b) (loaded loop.desk)
    own.1 near ⟨by have := pen.buf.write.1; omega, fun i hi => pen.buf.write.2 i (by omega)⟩
    pen.lined read even
    (by
      rw [loop.body]
      refine ⟨?_, field.mono fun _ h => h.1⟩
      rw [BitVec.toNat_add]
      change (_ + 56) % 2 ^ 64 % 4 = 0
      omega) number loop.stack loop.flag loop.args.buffer
  refine Served.block (from_pc pc put) fun t ⟨tpc, t2, t27, t11, tm⟩ => ?_
  have framed : Scan.Framed s.mem t.mem S.b 8 := fun a n away => by
    rw [tm]
    exact versionBytes_frame _ _ a n fun i hi => Nat.le_trans (by decide) (away i hi)
  have args := loop.args.kept fun off w _ fits => loop.desk.pen.buffer framed fits
  have desk := loop.desk.fill framed
  have method := desk.pen.method serves
  have call := wireLockCall (r := t.regs) (sp := (S.push 112).sp) (tab := S.tab) (loaded desk)
    own.1 read even method.1 t2 args.table method.2 (S.push 112).site
  refine Served.block (from_pc tpc call) fun u ⟨upc, u1, u2, u27, _, u10, u11, u12, u13, um⟩ => ?_
  have form : ShaReply.argument t.mem S.b 4 =
      Codec.encode (TxRead.body S.start tx).lockTime := by
    refine SerializerWord.read32 ?_
    rw [tm]
    exact versionBytes_read _ _ _
  have four : (Codec.encode (TxRead.body S.start tx).lockTime).length = 4 :=
    encodeBitVecLE_length 4 _
  have src := desk.pen.source (l := 4) (by decide)
  have prior := SerializerSize.outputs_prefix (body := TxRead.body S.start tx)
    (n := TxRead.count S.start (tx + 32))
  have total := whole.short
  refine desk.write (cap := 8) (input := Codec.encode (TxRead.body S.start tx).lockTime) serves
    (by change _ ≤ S.depth - 112; omega) (by decide) upc (by rw [u1]; decide) u2
    (u27.trans (t27.trans loop.thread)) (u10.trans args.digest) (u11.trans t11)
    (by rw [u12, four]; rfl) (by rw [u13, args.cap]; rfl) (by omega) um
    (by rw [four]; exact src.1) (by rw [four]; exact src.2) (by rw [four]; exact form)
    (Sink.wide plain (by simp only [List.length_append]; omega))
    (by change 0 + S.kind.fee ≤ _; omega) fun v vpc v2 v27 v11 _ desk => ?_
  have ret := wireLockReturn (r := v.regs) (o.regs 1) (loaded desk) own.1
    (by rw [v2]; exact desk.access) (by rw [v2]; exact desk.link) back
  refine Served.block (from_pc (vpc.trans u1) ret) fun q ⟨qpc, q2, q27, q10, _, qm⟩ => .done ?_
  have every : (TxRead.body S.start tx).outputs.val.length = TxRead.count S.start (tx + 32) :=
    TxRead.table_length
  rw [List.append_assoc, ← every, SerializerOutputs.complete] at desk
  refine (Desk.finish pen (by rw [qm]; exact desk) (by omega) ⟨qpc, ?_, q27.trans v27⟩
    (q10.trans v11)).weaken (by change 0 + S.kind.fee ≤ _; omega)
  rw [q2, v2]
  exact (S.pop 112).symm

/-- Every run from the entry appends the stripped serialization. -/
theorem body_run (pen : Pen p H S 64 msg s.mem) (pc : s.pc = btcdRV64TxEncodeBodyBase)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g)
    (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 296 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (whole : Tx p S tx) (body : s.regs 10 = tx)
    (table : s.regs 11 = S.tab) (digest : s.regs 12 = S.d) (protocol : s.regs 13 = 0)
    (mode : s.regs 14 = 1) (buffer : s.regs 15 = S.b) (len : s.regs 16 = 8)
    (cap : s.regs 17 = 8) (short : msg.length < 2 ^ 59) :
    Served p lib (Wrote p H S 56 0 (msg ++ Codec.encode (TxRead.body S.start tx)) s) s := by
  have low : e + 184 ≤ (S.push 112).depth := by change _ ≤ S.depth - 112; omega
  have inner : Tx p (S.push 112) tx := ⟨whole.spans, whole.lined, whole.full, whole.short⟩
  refine (version_run pen pc stack thread serves plain (by omega) code whole body table digest
    protocol mode buffer len cap (by omega)).bind fun t ⟨tpc, hold⟩ => ?_
  refine (input_count hold tpc inner serves plain (by omega) code short).bind fun u start => ?_
  refine inputs_run start inner serves plain low code (Nat.zero_le _) short fun v vpc loop => ?_
  refine (output_count loop vpc inner serves plain (by omega) code short).bind fun w start => ?_
  exact outputs_run start inner serves plain low code (Nat.zero_le _) short fun x xpc loop =>
    lock_run pen deep loop xpc even whole serves plain code short

end BtcLean.Impl.ISA.RV64.Wire
