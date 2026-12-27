import BtcLean.Impl.ISA.RV64.ExecuteWireInputStart
import BtcLean.Impl.ISA.RV64.ExecuteWireOutpointCall
import BtcLean.Impl.ISA.RV64.ExecuteWireScriptCall
import BtcLean.Impl.ISA.RV64.WireBytes
import BtcLean.Impl.ISA.RV64.WireOutpoint
import BtcLean.Impl.ISA.Spend.SerializerInputs

/-!
  # writeTxInBuf on RV64

  btcd writes one input as its outpoint, its unlocking script and its sequence
  number.

  Checked claims:
  * Every run from the entry appends the encoding of the input and returns a
    nil error.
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
  {row : Word} {e : Nat} {s : State}

private theorem stores (m : Memory) (sp : Word) (r : Nat → Word) :
    Changes (zone sp 80 56) m (inputSaved m sp r) := by
  unfold inputSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem fields (m : Memory) (sp : Word) (r : Nat → Word) :
    let out := inputSaved m sp r
    readLE out (sp + 0) 8 = r 1 ∧ readLE out (sp + 88) 8 = r 10 ∧ readLE out (sp + 96) 8 = r 11 ∧
      readLE out (sp + 112) 8 = r 14 ∧ readLE out (sp + 120) 8 = r 15 ∧
      readLE out (sp + 128) 8 = r 16 ∧ readLE out (sp + 136) 8 = r 17 := by
  dsimp only [inputSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- The encoding of an input, writer by writer. -/
private theorem encoded (x : TxIn) : Codec.encode x = Codec.encode x.prevout ++
    (CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length) ++ x.scriptSig.code.val) ++
      Codec.encode x.sequence := by
  rw [SerializerInputs.fields, ← List.append_assoc (Codec.encode x.prevout)]
  rfl

/-- Every run from the entry appends the input record. -/
theorem input_run (pen : Pen p H S 64 msg s.mem) (asks : Asks S btcdRV64WriteTxInBufBase s)
    (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 184 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (ptr : s.regs 14 = row)
    (buffer : s.regs 15 = S.b) (len : s.regs 16 = 8) (cap : s.regs 17 = 8)
    (record : Span (fun x => p.readable x ∧ S.I x) row 96) (lined : row.toNat % 8 = 0)
    (script : Span (fun x => p.readable x ∧ S.I x) (readLE S.start (row + 40) 8)
      (TxRead.count S.start (row + 40)))
    (full : TxRead.count S.start (row + 40) ≤ (readLE S.start (row + 56) 8).toNat ∧
      (readLE S.start (row + 56) 8).toNat < 2 ^ 63)
    (small : TxRead.count S.start (row + 40) < 2 ^ 32) (short : msg.length < 2 ^ 60) :
    Served p lib (Wrote p H S 56 0 (msg ++ Codec.encode (TxRead.input S.start row)) s) s := by
  have own := code (btcdRV64WriteTxInBufBase, btcdRV64WriteTxInBuf) (by simp [bodies, texts])
  have fee := Sink.free plain
  have o := pen.opening (k := 80) (n := 56) asks own.1 (by omega) (by omega) rfl le_rfl
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 80) 80 56 (s.regs 1) s.mem c out m) := own.now h.pen.frame
  have fixed (off l : Nat) (fits : off + l ≤ 96) := (record.field off l fits).mono fun _ h => h.2
  have first := inputStart (r := s.regs) (own.now pen.frame) own.1 (o.safe 144 (by decide))
    (o.write 144 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc asks.pc first) fun t
    ⟨tpc, t2, t27, t10, t11, _, _, t14, t15, _, t17, tm⟩ => ?_
  obtain ⟨f0, f88, f96, f112, f120, f128, f136⟩ := fields s.mem (S.push 80).sp s.regs
  rw [← tm] at f0 f88 f96 f112 f120 f128 f136
  have desk : Desk p H (S.push 80) 80 56 (s.regs 1) s.mem 0 msg t.mem :=
    .start o.pen (by rw [tm]; exact stores _ _ _)
      (by rwa [show (S.push 80).sp + 0 = (S.push 80).sp from BitVec.add_zero _] at f0)
  refine Served.block (from_pc tpc (inputOutpoint (r := t.regs) (loaded desk) own.1
    (by
      rw [t14, ptr]
      exact ⟨Nat.mod_one _, by simpa using (record.field 0 1 (by decide)).mono fun _ h => h.1⟩)))
    fun u ⟨upc, u1, u2, u27, u10, u11, _, _, u14, u15, _, u17, um⟩ => ?_
  refine (outpoint_run (S := S.push 80) (row := row) (msg := msg)
    (by rw [um]; exact desk.pen.less (by decide))
    ⟨upc, by rw [u1]; decide, u2.trans t2, u27.trans (t27.trans asks.thread),
      u10.trans (t10.trans asks.table), u11.trans (t11.trans asks.digest)⟩ serves
    (by change _ ≤ S.depth - 80; omega) code (u14.trans (t14.trans ptr))
    (u15.trans (t15.trans buffer)) (u17.trans (t17.trans cap))
    (by rw [← BitVec.add_zero row]; exact record.field 0 36 (by decide)) lined
    (Sink.wide plain (by omega))
    (by change 2 * S.kind.fee ≤ _; omega)).bind fun v wrote => ?_
  have wrote := wrote.free plain
  have keep {off : Nat} (high : 64 ≤ off) (fits : off + 8 ≤ 144) :=
    desk.keep wrote um (off := off) (l := 8) (by omega) fits
  have k112 := (keep (off := 112) (by decide) (by decide)).trans (f112.trans ptr)
  have k88 := (keep (off := 88) (by decide) (by decide)).trans (f88.trans asks.table)
  have k96 := (keep (off := 96) (by decide) (by decide)).trans (f96.trans asks.digest)
  have k120 := (keep (off := 120) (by decide) (by decide)).trans (f120.trans buffer)
  have k128 := (keep (off := 128) (by decide) (by decide)).trans (f128.trans len)
  have k136 := (keep (off := 136) (by decide) (by decide)).trans (f136.trans cap)
  have desk := desk.nest wrote um (by decide)
  have ask := wireScriptCall (r := v.regs) (sp := (S.push 80).sp) (src := row) (loaded desk) own.1
    (o.read 144 (by decide)) o.aligned (record.mono fun _ h => h.1) lined wrote.back.2.1 wrote.ok
    k112
  refine Served.block (from_pc (wrote.back.1.trans u1) ask) fun w
    ⟨wpc, w1, w2, w27, w10, w11, _, w13, w14, w15, w16, w17, w8, wm⟩ => ?_
  have w13 := w13.trans (desk.pen.frame.read (fixed 40 8 (by decide)))
  have w14 := w14.trans (desk.pen.frame.read (fixed 48 8 (by decide)))
  have w15 := w15.trans (desk.pen.frame.read (fixed 56 8 (by decide)))
  have size : (TxRead.slice S.start (row + 40)).length = TxRead.count S.start (row + 40) :=
    List.length_ofFn
  have shift : readLE S.start (row + 40 + 8) 8 = readLE S.start (row + 48) 8 := by
    rw [BitVec.add_assoc]
    rfl
  have amount : word (TxRead.count S.start (row + 40)) = readLE S.start (row + 48) 8 := by
    rw [TxRead.count, shift, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have six : (Codec.encode (TxRead.input S.start row).prevout).length = 36 := by
    change (ShaReply.argument S.start row 32 ++
      Codec.encode (TxRead.input S.start row).prevout.vout).length = 36
    have index : (Codec.encode (TxRead.input S.start row).prevout.vout).length = 4 :=
      encodeBitVecLE_length 4 _
    rw [List.length_append, index]
    simp [ShaReply.argument]
  refine (bytes_run (S := S.push 80) (msg := msg ++ Codec.encode (TxRead.input S.start row).prevout)
    (input := TxRead.slice S.start (row + 40)) (by rw [wm]; exact desk.pen.less (by decide))
    ⟨wpc, by rw [w1]; decide, w2, w27.trans wrote.back.2.2, w10.trans k88, w11.trans k96⟩ serves
    (by change _ ≤ S.depth - 80; omega) code w13 (by rw [w14, size, amount]; rfl)
    (by rw [w15, size]; exact full.1) (w16.trans k120) (w17.trans k128) (w8.trans k136)
    (by rw [size]; exact script.mono fun _ h => h.1)
    (by rw [size]; exact script.mono fun _ h => h.2)
    (by rw [size, amount, ← shift]; rfl)
    (by rw [w15]; exact full.2)
    (Sink.wide plain (by
      have few := CompactSize.encode_length_le
        (UInt64.ofNat (TxRead.slice S.start (row + 40)).length)
      rw [List.length_append, List.length_append, List.length_append, six, size]
      rw [size] at few
      omega))
    (by change 3 * S.kind.fee ≤ _; omega)).bind fun x wrote' => ?_
  have wrote' := wrote'.free plain
  have keep' {off : Nat} (high : 64 ≤ off) (fits : off + 8 ≤ 144) :=
    desk.keep wrote' wm (off := off) (l := 8) (by omega) fits
  have desk := desk.nest wrote' wm (by decide)
  have seq := fixed 88 4 (by decide)
  have number := wireSequenceRead (r := x.regs) (sp := (S.push 80).sp) (src := row) (dst := S.b)
    (v := (readLE S.start (row + 88) 4).truncate 32) (loaded desk) own.1 (o.read 144 (by decide))
    o.aligned
    ⟨by rw [BitVec.toNat_add]; change (_ + 88) % 2 ^ 64 % 4 = 0; omega,
      (record.field 88 4 (by decide)).mono fun _ h => h.1⟩ wrote'.back.2.1 wrote'.ok
    ((keep' (off := 136) (by decide) (by decide)).trans k136)
    ((keep' (off := 112) (by decide) (by decide)).trans k112)
    ((keep' (off := 120) (by decide) (by decide)).trans k120)
    (congrArg _ (desk.pen.frame.read seq))
  refine Served.block (from_pc (wrote'.back.1.trans w1) number) fun y
    ⟨ypc, y2, y27, y5, y11, parts, ym⟩ => ?_
  have desk := ym.symm ▸ desk
  have apart : DisjointRead S.b 4 btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size :=
    fun i hi => Nat.le_trans (by decide) (o.away i hi)
  obtain ⟨mapped, ex, gap⟩ := wireSequenceSite (dst := S.b) (loaded desk) own.1 apart
  have put := wireStore (r := y.regs) (dst := S.b) mapped ex gap
    ⟨by have := pen.buf.write.1; omega, fun i hi => pen.buf.write.2 i (by omega)⟩ pen.lined y11
    parts
  refine Served.block (from_pc (ypc.trans (BitVec.add_zero _).symm) put) fun z ⟨zpc, zr, zm⟩ => ?_
  have framed : Scan.Framed y.mem z.mem S.b 8 := fun a n away => by
    rw [zm]
    exact versionBytes_frame _ _ a n fun i hi => Nat.le_trans (by decide) (away i hi)
  have stay {off : Nat} (fits : off + 8 ≤ 144) := desk.pen.buffer framed (off := off) (w := 8) fits
  have desk := desk.fill framed
  have method := desk.pen.method serves
  rw [ym] at stay
  have call := wireSequenceCall (r := z.regs) (sp := (S.push 80).sp) (table := S.tab) (loaded desk)
    own.1 (o.read 144 (by decide)) o.aligned method.1 method.2 (by rw [zr]; exact y2)
    ((stay (off := 88) (by decide)).trans
      ((keep' (off := 88) (by decide) (by decide)).trans k88)) (S.push 80).site
  refine Served.block (from_pc (zpc.trans (by rw [BitVec.add_assoc]; rfl)) call) fun a
    ⟨apc, a1, a2, a27, a10, a11, a12, a13, am⟩ => ?_
  have form : ShaReply.argument z.mem S.b 4 =
      Codec.encode (TxRead.input S.start row).sequence := by
    refine SerializerWord.read32 ?_
    rw [zm]
    exact versionBytes_read _ _ _
  have four : (Codec.encode (TxRead.input S.start row).sequence).length = 4 := by
    rw [← form]
    simp [ShaReply.argument]
  have src := desk.pen.source (l := 4) (by decide)
  have count := CompactSize.encode_length_le
    (UInt64.ofNat (TxRead.slice S.start (row + 40)).length)
  refine desk.write (cap := 8) (input := Codec.encode (TxRead.input S.start row).sequence) serves
    (by change _ ≤ S.depth - 80; omega) (by decide) apc (by rw [a1]; decide) a2
    (by rw [a27, zr, y27, wrote'.back.2.2])
    (a10.trans ((stay (off := 96) (by decide)).trans
      ((keep' (off := 96) (by decide) (by decide)).trans k96)))
    (by rw [a11, zr, y11]) (by rw [a12, four]; rfl) (by rw [a13, zr, y5]; rfl) (by omega) am
    (by rw [four]; exact src.1) (by rw [four]; exact src.2) (by rw [four]; exact form)
    (Sink.wide plain (by
      simp only [List.length_append]
      omega))
    (by change 0 + 0 + 0 + S.kind.fee ≤ _; omega) fun b bpc b2 b27 b11 _ desk => ?_
  have ret := wireSequenceReturn (r := b.regs) (s.regs 1) (loaded desk) own.1
    (by rw [b2]; exact desk.access) (by rw [b2]; exact desk.link) asks.even
  refine Served.block (from_pc (bpc.trans a1) ret) fun q ⟨qpc, q2, q27, q10, _, qm⟩ => .done ?_
  have whole : msg ++ Codec.encode (TxRead.input S.start row).prevout ++
      CompactSize.encode (UInt64.ofNat (TxRead.slice S.start (row + 40)).length) ++
        TxRead.slice S.start (row + 40) ++ Codec.encode (TxRead.input S.start row).sequence =
      msg ++ Codec.encode (TxRead.input S.start row) := by
    rw [encoded]
    simp only [List.append_assoc]
    rfl
  rw [whole] at desk
  refine (Desk.finish pen (by rw [qm]; exact desk) (by omega) ⟨qpc, ?_, q27.trans b27⟩
    (q10.trans b11)).weaken (by change 0 + 0 + 0 + S.kind.fee ≤ _; omega)
  rw [q2, b2]
  exact (S.pop 80).symm

end BtcLean.Impl.ISA.RV64.Wire
