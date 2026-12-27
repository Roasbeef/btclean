import BtcLean.Impl.ISA.RV64.ExecuteWireOutputCall
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputReturn
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputSave
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputScript
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputStart
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputStore
import BtcLean.Impl.ISA.RV64.WireBytes
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Impl.ISA.Spend.BodyRanges
import BtcLean.Impl.ISA.Spend.SerializerOutputs

/-!
  # WriteTxOutBuf on RV64

  btcd writes one output as its amount and its locking script. The amount goes
  through the shared buffer.

  Checked claims:
  * Every run from the entry appends the encoding of the output and returns a
    nil error.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {row : Word} {e fee : Nat} {s : State}

private theorem stores (m : Memory) (sp : Word) (r : Nat → Word) :
    Changes (zone sp 80 56) m (outputSaved m sp r) := by
  unfold outputSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem spills (m : Memory) (sp : Word) (r : Nat → Word) :
    Changes (zone sp 80 56) m (outputSpills m sp r) := by
  unfold outputSpills
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem saved (m : Memory) (sp : Word) (r : Nat → Word) :
    readLE (outputSaved m sp r) (sp + 0) 8 = r 1 := by
  dsimp only [outputSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

private theorem fields (m : Memory) (sp : Word) (r : Nat → Word) :
    let out := outputSpills m sp r
    readLE out (sp + 0) 8 = readLE m (sp + 0) 8 ∧ readLE out (sp + 88) 8 = r 10 ∧
      readLE out (sp + 96) 8 = r 11 ∧ readLE out (sp + 112) 8 = r 14 ∧
      readLE out (sp + 120) 8 = r 15 ∧ readLE out (sp + 128) 8 = r 16 ∧
      readLE out (sp + 136) 8 = r 17 := by
  dsimp only [outputSpills]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- Every run from the entry appends the output record. -/
theorem output_run (pen : Pen p H S 64 msg s.mem) (asks : Asks S btcdRV64WriteTxOutBufBase s)
    (serves : S.Serves p lib H e) (deep : e + 184 ≤ S.depth)
    (code : ∀ t ∈ bodies, Linked p S.I S.start t) (ptr : s.regs 14 = row)
    (buffer : s.regs 15 = S.b) (len : s.regs 16 = 8) (cap : s.regs 17 = 8)
    (record : Span (fun x => p.readable x ∧ S.I x) row 32) (lined : row.toNat % 8 = 0)
    (script : Span (fun x => p.readable x ∧ S.I x) (readLE S.start (row + 8) 8)
      (TxRead.count S.start (row + 8)))
    (full : TxRead.count S.start (row + 8) ≤ (readLE S.start (row + 24) 8).toNat ∧
      (readLE S.start (row + 24) 8).toNat < 2 ^ 63)
    (short : S.kind.Fits (msg ++ Codec.encode (TxRead.output S.start row)).length)
    (cash : 4 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H S 56 (4 * S.kind.fee) (msg ++ Codec.encode (TxRead.output S.start row))
      s) s := by
  have own := code (btcdRV64WriteTxOutBufBase, btcdRV64WriteTxOutBuf) (by simp [bodies, texts])
  have o := pen.opening (k := 80) (n := 56) asks own.1 (by omega) (by omega) rfl le_rfl
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 80) 80 56 (s.regs 1) s.mem c out m) := own.now h.pen.frame
  have fixed (off l : Nat) (fits : off + l ≤ 32) := (record.field off l fits).mono fun _ h => h.2
  have whole : Span (fun x => p.readable x ∧ S.I x) row 8 := by
    simpa using record.field 0 8 (by decide)
  have first := outputStart (r := s.regs) (own.now pen.frame) own.1 (o.safe 128 (by decide))
    (o.write 128 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc asks.pc first) fun t
    ⟨tpc, t2, t27, t10, t11, _, t14, t15, t16, t17, tm⟩ => ?_
  have desk : Desk p H (S.push 80) 80 56 (s.regs 1) s.mem 0 msg t.mem :=
    .start o.pen (by rw [tm]; exact stores _ _ _) (by
      rw [tm]
      exact (congrArg (readLE _ · 8) (BitVec.add_zero _).symm).trans (saved s.mem _ s.regs))
  have save := outputSave (r := t.regs) (sp := (S.push 80).sp) (loaded desk) own.1
    (o.safe 144 (by decide)) (o.write 144 (by decide)) o.aligned t2
    (by
      rw [t14, ptr]
      exact ⟨Nat.mod_one _, by simpa using (record.field 0 1 (by decide)).mono fun _ h => h.1⟩)
    (t16.trans len)
  refine Served.block (from_pc tpc save) fun u
    ⟨upc, u2, u27, u10, u11, _, u14, u15, u16, u17, um⟩ => ?_
  obtain ⟨f0, f88, f96, f112, f120, f128, f136⟩ := fields t.mem (S.push 80).sp t.regs
  rw [← um] at f0 f88 f96 f112 f120 f128 f136
  rw [show (S.push 80).sp + 0 = (S.push 80).sp from BitVec.add_zero _] at f0
  have desk := desk.store (by rw [um]; exact spills _ _ _) f0
  have value := desk.pen.frame.read (whole.mono fun _ h => h.2)
  have amt := outputAmount (r := u.regs) (loaded desk) own.1
    (by rw [u15, t15, buffer]; exact o.away) (by rw [u15, t15, buffer]; exact pen.buf.write)
    (by rw [u15, t15, buffer]; exact pen.lined)
    (by rw [u14, t14, ptr]; exact ⟨lined, whole.mono fun _ h => h.1⟩)
  refine Served.block (from_pc upc amt) fun v ⟨vpc, v2, v27, v10, v11, v15, v16, v17, vm⟩ => ?_
  rw [u15, t15, buffer, u14, t14, ptr, value] at vm
  have framed : Scan.Framed u.mem v.mem S.b 8 := by
    rw [vm]
    exact amountBytes_frame _ _
  have stay {off : Nat} (fits : off + 8 ≤ 144) := desk.pen.buffer framed (off := off) (w := 8) fits
  have desk := desk.fill framed
  have method := desk.pen.method serves
  have call := outputAmountCall (r := v.regs) (loaded desk) own.1
    (by rw [v10, u10, t10, asks.table]; exact method.1)
    (by rw [v10, u10, t10, asks.table]; exact method.2) (S.push 80).site
  refine Served.block (from_pc vpc call) fun w ⟨wpc, w1, w2, w27, _, w10, w11, w12, w13, wm⟩ => ?_
  have form : ShaReply.argument v.mem S.b 8 = Codec.encode (TxRead.output S.start row).value :=
    SerializerWord.read64 (by rw [vm]; exact amountBytes_read _ _ _)
  have eight : (Codec.encode (TxRead.output S.start row).value).length = 8 :=
    encodeBitVecLE_length 8 _
  have joined : msg ++ Codec.encode (TxRead.output S.start row).value ++
      CompactSize.encode (UInt64.ofNat (TxRead.slice S.start (row + 8)).length) ++
        TxRead.slice S.start (row + 8) = msg ++ Codec.encode (TxRead.output S.start row) := by
    rw [SerializerOutputs.fields]
    simp only [List.append_assoc]
    rfl
  have src := desk.pen.source (l := 8) le_rfl
  refine desk.write (cap := 8) (input := Codec.encode (TxRead.output S.start row).value) serves
    (by change _ ≤ S.depth - 80; omega) (by decide) wpc (by rw [w1]; decide)
    (w2.trans (v2.trans u2)) (by rw [w27, v27, u27, t27, asks.thread]; rfl)
    (by rw [w10, v11, u11, t11, asks.digest]; rfl) (by rw [w11, v15, u15, t15, buffer])
    (by rw [w12, v16, u16, t16, len, eight]; rfl) (by rw [w13, v17, u17, t17, cap]; rfl)
    (by omega) wm (by rw [eight]; exact src.1) (by rw [eight]; exact src.2)
    (by rw [eight]; exact form)
    (short.le (by rw [← joined]; simp only [List.length_append]; omega))
    (by change 0 + S.kind.fee ≤ _; omega) fun x xpc x2 x27 x11 effect after => ?_
  have keep {off : Nat} (high : 40 ≤ off) (fits : off + 8 ≤ 144) :=
    (desk.hold effect (off := off) (w := 8) (by omega) fits).trans
      (stay fits)
  have k112 := (keep (off := 112) (by decide) (by decide)).trans (f112.trans (t14.trans ptr))
  have k88 := (keep (off := 88) (by decide) (by decide)).trans (f88.trans (t10.trans asks.table))
  have k96 := (keep (off := 96) (by decide) (by decide)).trans (f96.trans (t11.trans asks.digest))
  have k120 := (keep (off := 120) (by decide) (by decide)).trans (f120.trans (t15.trans buffer))
  have k128 := (keep (off := 128) (by decide) (by decide)).trans (f128.trans (t16.trans len))
  have k136 := (keep (off := 136) (by decide) (by decide)).trans (f136.trans (t17.trans cap))
  have desk := after
  have ask := outputScriptCall (r := x.regs) (sp := (S.push 80).sp) (src := row) (loaded desk)
    own.1 (o.read 144 (by decide)) o.aligned (record.mono fun _ h => h.1) lined x2 x11 k112
  refine Served.block (from_pc (xpc.trans w1) ask) fun y
    ⟨ypc, y1, y2, y27, y10, y11, _, y13, y14, y15, y16, y17, y8, ym⟩ => ?_
  have y13 := y13.trans (desk.pen.frame.read (fixed 8 8 (by decide)))
  have y14 := y14.trans (desk.pen.frame.read (fixed 16 8 (by decide)))
  have y15 := y15.trans (desk.pen.frame.read (fixed 24 8 (by decide)))
  have size : (TxRead.slice S.start (row + 8)).length = TxRead.count S.start (row + 8) :=
    List.length_ofFn
  have shift : readLE S.start (row + 8 + 8) 8 = readLE S.start (row + 16) 8 := by
    rw [BitVec.add_assoc]
    rfl
  have amount : word (TxRead.count S.start (row + 8)) = readLE S.start (row + 16) 8 := by
    rw [TxRead.count, shift, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine (bytes_run (S := S.push 80) (msg := msg ++ Codec.encode (TxRead.output S.start row).value)
    (input := TxRead.slice S.start (row + 8)) (by rw [ym]; exact desk.pen.less (by decide))
    ⟨ypc, by rw [y1]; decide, y2, y27.trans x27, y10.trans k88, y11.trans k96⟩ serves
    (by change _ ≤ S.depth - 80; omega) code y13 (by rw [y14, size, amount]; rfl)
    (by rw [y15, size]; exact full.1) (y16.trans k120) (y17.trans k128) (y8.trans k136)
    (by rw [size]; exact script.mono fun _ h => h.1)
    (by rw [size]; exact script.mono fun _ h => h.2)
    (by rw [size, amount, ← shift]; rfl)
    (by rw [y15]; exact full.2) (by rw [joined]; exact short) (by
      rw [ym]
      exact desk.room (by change 0 + S.kind.fee + 3 * S.kind.fee ≤ _; omega))).bind
    fun z wrote => ?_
  have desk := desk.nest wrote ym (by decide)
  have ret := outputReturn (r := z.regs) (s.regs 1) (loaded desk) own.1
    (by rw [wrote.back.2.1]; exact desk.access) (by rw [wrote.back.2.1]; exact desk.link) asks.even
  refine Served.block (from_pc (wrote.back.1.trans y1) ret) fun q ⟨qpc, q2, q27, q10, _, qm⟩ =>
    .done ?_
  rw [joined] at desk
  refine (Desk.finish pen (by rw [qm]; exact desk) (by omega)
    ⟨qpc, ?_, q27.trans wrote.back.2.2⟩ (q10.trans wrote.ok)).weaken
    (by change 0 + S.kind.fee + 3 * S.kind.fee ≤ _; omega)
  rw [q2, wrote.back.2.1]
  exact (S.pop 80).symm

end BtcLean.Impl.ISA.RV64.Wire
