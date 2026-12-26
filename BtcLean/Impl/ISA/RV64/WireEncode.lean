import BtcLean.Impl.ISA.RV64.ExecuteSerializerBody
import BtcLean.Impl.ISA.RV64.ExecuteSerializerDefer
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferCall
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferReturn
import BtcLean.Impl.ISA.RV64.WireBody
import BtcLean.Impl.ISA.RV64.WireBorrow
import BtcLean.Impl.ISA.RV64.WireDefer
import BtcLean.Impl.ISA.RV64.WireSent

/-!
  # BtcEncode on RV64

  MsgTx.BtcEncode gets a buffer, defers its return, and runs the serializer.

  Checked claims:
  * Every run from the entry appends the stripped serialization of the
    transaction to the digest and returns a nil error. The caller sees no
    trace of the buffer, whether it came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {e fee : Nat} {s : State} {tx sp b chan : Word} {m heap : Memory}

/-- The code of BtcEncode and of all functions that it calls. -/
def encodeTexts : List (Word × Array (BitVec 8)) := borrowTexts ++ deferTexts ++ texts

private theorem arm_stores : Changes (zone sp 160 32) m (serializerDeferred m sp b chan) := by
  unfold serializerDeferred
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem arm_frame : Scan.Framed m (serializerDeferred m sp b chan) sp 160 := by
  unfold serializerDeferred
  iterate 7 refine Scan.Framed.write (by decide) ?_
  exact fun _ _ _ => rfl

private theorem arm_fields :
    let out := serializerDeferred m sp b chan
    readLE out (sp + 0) 8 = readLE m (sp + 0) 8 ∧
      readLE out (sp + 88) 8 = btcdRV64TxEncodeDeferBase ∧ readLE out (sp + 96) 8 = chan ∧
      readLE out (sp + 104) 8 = b ∧ readLE out (sp + 112) 8 = 8 ∧ readLE out (sp + 120) 8 = 8 ∧
      readLE out (sp + 152) 8 = sp + 88 := by
  dsimp only [serializerDeferred]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

private theorem result_stores (x y : Word) : Changes (zone sp 160 32) m (deferSaved m sp x y) := by
  unfold deferSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem result_fields (x y : Word) :
    let out := deferSaved m sp x y
    readLE out (sp + 0) 8 = readLE m (sp + 0) 8 ∧ readLE out (sp + 72) 8 = x ∧
      readLE out (sp + 96) 8 = readLE m (sp + 96) 8 ∧
      readLE out (sp + 104) 8 = readLE m (sp + 104) 8 ∧
      readLE out (sp + 112) 8 = readLE m (sp + 112) 8 ∧
      readLE out (sp + 120) 8 = readLE m (sp + 120) 8 := by
  dsimp only [deferSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- From the serialization on, a run writes the transaction, gives the buffer
back and returns. The state `o` is the one at the entry. -/
private theorem finish_run {o : State} (line : Line p H S 40 msg o.mem)
    (even : o.regs 1 &&& ~~~1 = o.regs 1) (calls : ShaWrites p lib H e fee)
    (pool : Pool p lib H e) (deep : e + 456 ≤ S.depth)
    (code : ∀ t ∈ encodeTexts, Linked p S.I S.start t)
    (cell : Span p.readable btcdRV64BinarySerializer 8 ∧ Span S.I btcdRV64BinarySerializer 8)
    (whole : Tx p S tx) (short : msg.length < 2 ^ 59)
    (pc : s.pc = btcdRV64TxEncodeBase + 142) (stack : s.regs 2 = (S.push 160).sp)
    (thread : s.regs 27 = S.g) (ptr : s.regs 5 = b) (cap : s.regs 6 = 8) (len : s.regs 16 = 8)
    (grant : Granted p H b 8 o.mem s.mem) (args : Kept (S.push 160) tx s.mem)
    (bench : Bench p H (S.push 160) 160 32 [] (o.regs 1) o.mem (H.charge 8) msg s.mem) :
    Served p lib (Sent p H S 32 (H.charge 8) (msg ++ Codec.encode (TxRead.body S.start tx)) o)
      s := by
  have own := code (btcdRV64TxEncodeBase, btcdRV64TxEncode) (by simp [encodeTexts, borrowTexts])
  let T : Spot := { S.push 160 with b := b }
  have low := line.push (k := 160) (n := 200) (by omega) rfl (by decide)
  obtain ⟨write, read, align⟩ := bench.area
  have pen : Pen p H T 200 msg s.mem := {
    toLine := ⟨bench.frame, bench.table, bench.sink⟩
    buf := .fresh low.frame grant.2.1 grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2
    lined := grant.1 rfl
    gap := low.sink.miss grant.2.2.2.1 }
  have slot : DataAccess p.readable btcdRV64BinarySerializer 8 := ⟨by decide, cell.1⟩
  have arm := serializerArm (r := s.regs) (sp := T.sp) (own.now bench.frame) own.1
    (codeAway (by simpa using write.field 0 160 (by decide)) own.1.2)
    (by simpa using write.field 0 160 (by decide)) align stack slot len cap
  refine Served.block (from_pc pc arm) fun t ⟨tpc, t2, t27, t5, t6, t16, tm⟩ => ?_
  rw [ptr] at t5 tm
  rw [bench.frame.read cell.2] at tm
  obtain ⟨f0, f88, f96, f104, f112, f120, f152⟩ := arm_fields (m := s.mem) (sp := T.sp) (b := b)
    (chan := readLE S.start btcdRV64BinarySerializer 8)
  change t.mem = serializerDeferred s.mem T.sp b (readLE S.start btcdRV64BinarySerializer 8) at tm
  rw [← tm] at f0 f88 f96 f104 f112 f120 f152
  have desk : Desk p H T 160 32 (o.regs 1) s.mem 0 msg t.mem :=
    .start pen (by rw [tm]; exact arm_stores) (by
      rw [show T.sp + 0 = T.sp from BitVec.add_zero _] at f0
      exact f0.trans bench.link)
  have args : Kept T tx t.mem := by
    refine args.same fun off w high fits => ?_
    have framed : Scan.Framed s.mem t.mem T.sp 160 := by
      rw [tm]
      exact arm_frame
    exact above framed (by omega) (by omega)
  obtain ⟨a168, a176, a184, a192, a196⟩ := args
  have go := serializerBody (r := t.regs) (own.now desk.frame) own.1 read align t2
  refine Served.block (from_pc tpc go) fun u
    ⟨upc, u1, u2, u27, u10, u11, u12, u13, u14, u15, u16, u17, um⟩ => ?_
  have inner : Tx p T tx := ⟨whole.spans, whole.lined, whole.full, whole.short⟩
  have deep' : e + 296 ≤ T.depth := by change _ ≤ S.depth - 160; omega
  refine (body_run (S := T) (by rw [um]; exact desk.pen.less (by decide)) upc
    (by rw [u1]; decide) u2 (by rw [u27, t27, thread]; rfl) calls deep'
    (fun q mem => code q (List.mem_append_right _ mem)) inner (u10.trans a168) (u11.trans a176)
    (u12.trans a184) (u13.trans a192) (u14.trans a196) (u15.trans t5) (u16.trans t16)
    (u17.trans t6) short).bind fun v wrote => ?_
  have keep {off : Nat} (high : 64 ≤ off) (fits : off + 8 ≤ 200) :=
    desk.keep wrote um (off := off) (l := 8) high fits
  have g88 := (keep (off := 88) (by decide) (by decide)).trans f88
  have g96 := (keep (off := 96) (by decide) (by decide)).trans f96
  have g104 := (keep (off := 104) (by decide) (by decide)).trans f104
  have g112 := (keep (off := 112) (by decide) (by decide)).trans f112
  have g120 := (keep (off := 120) (by decide) (by decide)).trans f120
  have g152 := (keep (off := 152) (by decide) (by decide)).trans f152
  have desk := desk.nest wrote um (by decide)
  obtain ⟨⟨vpc, v2, v27⟩, ok, _, _⟩ := wrote
  have call := wireDeferCall (r := v.regs) (sp := T.sp) (own.now desk.frame) own.1
    (codeAway (by simpa using write.field 0 160 (by decide)) own.1.2)
    (by simpa using write.field 0 160 (by decide)) (by simpa using read.field 0 160 (by decide))
    align v2 g152 g88
  refine Served.block (from_pc (vpc.trans u1) call) fun w ⟨wpc, w1, w2, w27, w26, wm⟩ => ?_
  obtain ⟨r0, r72, r96, r104, r112, r120⟩ := result_fields (m := v.mem) (sp := T.sp) (v.regs 10)
    (v.regs 11)
  rw [← wm] at r0 r72 r96 r104 r112 r120
  have desk := desk.store (heap := w.mem) (by rw [wm]; exact result_stores _ _) (by
    rwa [show T.sp + 0 = T.sp from BitVec.add_zero _] at r0)
  have mine := desk.extra _ (.head _)
  have closure : Deferred (T.sp + word 88) (readLE T.start btcdRV64BinarySerializer 8) T.b
      w.mem := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
    · exact r96.trans g96
    · exact r104.trans g104
    · exact r112.trans g112
    exact r120.trans g120
  have deferred : ∀ t ∈ deferTexts, Linked p S.I S.start t := fun q mem => code q (by
    simp only [encodeTexts, List.mem_append]
    exact .inl (.inr mem))
  refine (defer_run (S := T) (l := 88) Defer.send_encode Defer.leave_encode (by decide)
    desk.toLine wpc (by rw [w1]; decide) w2 (by rw [w27, v27]) pool (by omega)
    (deferred _ (.head _)) deferred cell.2 w26 ⟨by decide, by decide, by decide⟩ closure mine
    desk.lined).bind fun x ⟨xpc, x2, x27, gift⟩ => ?_
  have none : ∀ x, S.I x → Outside [] x := fun _ _ r no => absurd no List.not_mem_nil
  have frame := desk.frame.given gift mine mine.apart none
  have kept {off : Nat} (fits : off + 8 ≤ 200) :
      readLE x.mem (T.sp + word off) 8 = readLE w.mem (T.sp + word off) 8 :=
    gift.read (desk.frame.slot fits) (mine.frame desk.frame fits).flip fun r no =>
      absurd no List.not_mem_nil
  have link := kept (off := 0) (by decide)
  rw [show T.sp + word 0 = T.sp from BitVec.add_zero _] at link
  have back := wireDeferReturn (r := x.regs) (o.regs 1) (own.now frame) own.1
    (by simpa using read.field 0 160 (by decide)) align x2 (link.trans desk.link) even
  refine Served.block (from_pc (xpc.trans w1) back) fun y
    ⟨ypc, y2, y27, y10, _, ym⟩ => .done ?_
  have own : GoEffect p writerAssert H T.sp ((T.b, 8) :: (S.d, 120) :: ([] ++ zone T.sp 160 32))
      0 s.mem w.mem := (desk.effect.weaken (by omega)).mono fun r mem => ⟨r, by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at mem ⊢
    tauto, .refl r⟩
  have all := (bench.effect.absorb grant.2.2.2.1 own).release grant.2.2.2.1
    (gift.mono fun r no => absurd no List.not_mem_nil)
  refine ⟨⟨ypc, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [y2]
    exact (S.pop 160).symm
  · rw [y27, x27]
    rfl
  · rw [y10]
    exact (kept (off := 72) (by decide)).trans (r72.trans ok)
  · rw [ym]
    exact GoSink.stream_same desk.sink.stream fun i hi =>
      gift.kept _ (desk.sink.safe.2 i hi) (desk.gap i hi) fun r no => absurd no List.not_mem_nil
  rw [ym]
  exact lift_zone (os := []) line.frame all (by omega)

/-- Every run of BtcEncode from its entry appends the stripped serialization of
the transaction to the digest and returns nil. -/
theorem encode_run (line : Line p H S 40 msg s.mem) (pc : s.pc = btcdRV64TxEncodeBase)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g)
    (calls : ShaWrites p lib H e fee) (pool : Pool p lib H e) (deep : e + 456 ≤ S.depth)
    (code : ∀ t ∈ encodeTexts, Linked p S.I S.start t)
    (byte : Constant p S.I S.start (btcdRV64ByteTypeBase, btcdRV64ByteType))
    (cell : Span p.readable btcdRV64BinarySerializer 8 ∧ Span S.I btcdRV64BinarySerializer 8)
    (whole : Tx p S tx) (body : s.regs 10 = tx) (table : s.regs 11 = S.tab)
    (digest : s.regs 12 = S.d) (protocol : s.regs 13 = 0) (mode : s.regs 14 = 1)
    (room : H.charge 8 ≤ H.room s.mem) (short : msg.length < 2 ^ 59) :
    Served p lib (Sent p H S 32 (H.charge 8) (msg ++ Codec.encode (TxRead.body S.start tx)) s)
      s :=
  borrow_run line pc stack thread pool (by omega) (fun t mem => code t (by
      simp only [encodeTexts, List.mem_append]
      exact .inl (.inl mem))) byte cell body table digest protocol mode room
    fun _ _ tpc t2 t27 t5 t6 t16 grant args bench =>
      finish_run line even calls pool deep code cell whole short tpc t2 t27 t5 t6 t16 grant args
        bench

end BtcLean.Impl.ISA.RV64.Wire
