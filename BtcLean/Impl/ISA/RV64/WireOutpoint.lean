import BtcLean.Impl.ISA.RV64.ExecuteWireHashCall
import BtcLean.Impl.ISA.RV64.ExecuteWireOutpointStart
import BtcLean.Impl.ISA.RV64.ExecuteWireWordCall
import BtcLean.Impl.ISA.RV64.ExecuteWireWordRead
import BtcLean.Impl.ISA.RV64.ExecuteWireWordReturn
import BtcLean.Impl.ISA.RV64.ExecuteWireWordStore
import BtcLean.Impl.ISA.RV64.WireOpening
import BtcLean.Impl.ISA.RV64.WireTexts
import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.Spend.BodyRanges

/-!
  # writeOutPointBuf on RV64

  btcd passes the 32 bytes of the previous transaction id to the writer from
  the input record. It copies the output index to the shared buffer first.

  Checked claims:
  * Every run from the entry appends the encoding of the outpoint and returns
    a nil error.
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
    Changes (zone sp 40 56) m (outpointSaved m sp r) := by
  unfold outpointSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem fields (m : Memory) (sp : Word) (r : Nat → Word) :
    let out := outpointSaved m sp r
    readLE out (sp + 0) 8 = r 1 ∧ readLE out (sp + 48) 8 = r 10 ∧ readLE out (sp + 56) 8 = r 11 ∧
      readLE out (sp + 72) 8 = r 14 ∧ readLE out (sp + 80) 8 = r 15 ∧
      readLE out (sp + 96) 8 = r 17 := by
  dsimp only [outpointSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- Every run from the entry appends the outpoint of the input record. -/
theorem outpoint_run (pen : Pen p H S 64 msg s.mem)
    (asks : Asks S btcdRV64WriteOutPointBufBase s) (serves : S.Serves p lib H e)
    (deep : e + 40 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (ptr : s.regs 14 = row) (buffer : s.regs 15 = S.b) (cap : s.regs 17 = 8)
    (record : Span (fun x => p.readable x ∧ S.I x) row 36) (lined : row.toNat % 8 = 0)
    (short : S.kind.Fits (msg.length + 36)) (cash : 2 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H S 56 (2 * S.kind.fee)
      (msg ++ Codec.encode (TxRead.input S.start row).prevout) s) s := by
  have own := code (btcdRV64WriteOutPointBufBase, btcdRV64WriteOutPointBuf)
      (by simp [bodies, texts])
  have o := pen.opening (k := 40) (n := 56) asks own.1 (by omega) (by omega) rfl le_rfl
  have deep' : e ≤ (S.push 40).depth := by change e ≤ S.depth - 40; omega
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem c out m) := own.now h.pen.frame
  have first := outpointStart (r := s.regs) (own.now pen.frame) own.1 (o.safe 104 (by decide))
    (o.write 104 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc asks.pc first) fun t ⟨tpc, t2, t27, t10, t11, t14, tm⟩ => ?_
  obtain ⟨f0, f48, f56, f72, f80, f96⟩ := fields s.mem (S.push 40).sp s.regs
  rw [← tm] at f0 f48 f56 f72 f80 f96
  have desk : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem 0 msg t.mem :=
    .start o.pen (by rw [tm]; exact stores _ _ _)
      (by rwa [show (S.push 40).sp + 0 = (S.push 40).sp from BitVec.add_zero _] at f0)
  have method := desk.pen.method serves
  have hash := outpointHash (r := t.regs) (loaded desk) own.1
    (by
      rw [t14, ptr]
      exact ⟨Nat.mod_one _, by simpa using (record.field 0 1 (by decide)).mono fun _ h => h.1⟩)
    (by rw [t10, asks.table]; exact method.1) (by rw [t10, asks.table]; exact method.2)
    (S.push 40).site
  refine Served.block (from_pc tpc hash) fun u
    ⟨upc, u1, u2, u27, _, u10, u11, u12, u13, um⟩ => ?_
  have id : Span (fun x => p.readable x ∧ S.I x) row 32 := by
    simpa using record.field 0 32 (by decide)
  have size : (ShaReply.argument S.start row 32).length = 32 := by simp [ShaReply.argument]
  refine desk.write (cap := 32) (input := ShaReply.argument S.start row 32) serves deep' le_rfl
    upc (by rw [u1]; decide) (u2.trans t2) (u27.trans (t27.trans asks.thread))
    (u10.trans (t11.trans asks.digest)) (u11.trans (t14.trans ptr)) (by rw [u12, size]; rfl)
    (by rw [u13]; rfl) (by rw [size]) um
    (by rw [size]; exact .input desk.pen.frame (id.mono fun _ h => h.1) (id.mono fun _ h => h.2))
    (by rw [size]; exact fun r mem i hi => (desk.pen.sink.owned r mem).apart _ (id.2 i hi).2)
    (by rw [size]; exact desk.pen.frame.argument (id.mono fun _ h => h.2))
    (by rw [size]; exact short.le (by omega))
    (by change 0 + S.kind.fee ≤ _; omega) fun v vpc v2 v27 v11 effect after => ?_
  have keep {off : Nat} (high : 40 ≤ off) (fits : off + 8 ≤ 104) :=
    desk.hold effect (off := off) (w := 8) (by omega) fits
  have desk := after
  have vout := (record.field 32 4 (by decide)).mono fun _ h => h.2
  have index := wireIndexRead (r := v.regs) (sp := (S.push 40).sp) (src := row) (dst := S.b)
    (v := (readLE S.start (row + 32) 4).truncate 32) (loaded desk) own.1 (o.read 104 (by decide))
    o.aligned
    ⟨by rw [BitVec.toNat_add]; change (_ + 32) % 2 ^ 64 % 4 = 0; omega,
      (record.field 32 4 (by decide)).mono fun _ h => h.1⟩ v2 v11
    ((keep (off := 96) (by decide) (by decide)).trans (f96.trans cap))
    ((keep (off := 72) (by decide) (by decide)).trans (f72.trans ptr))
    ((keep (off := 80) (by decide) (by decide)).trans (f80.trans buffer))
    (congrArg _ (desk.pen.frame.read vout))
  refine Served.block (from_pc (vpc.trans u1) index) fun w
    ⟨wpc, w2, w27, w5, w11, parts, wm⟩ => ?_
  have desk := wm.symm ▸ desk
  have apart : DisjointRead S.b 4 btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size :=
    fun i hi => Nat.le_trans (by decide) (o.away i hi)
  obtain ⟨mapped, ex, gap⟩ := wireIndexSite (dst := S.b) (loaded desk) own.1 apart
  have put := wireStore (r := w.regs) (dst := S.b) mapped ex gap
    ⟨by have := pen.buf.write.1; omega, fun i hi => pen.buf.write.2 i (by omega)⟩ pen.lined w11
    parts
  refine Served.block (from_pc (wpc.trans (BitVec.add_zero _).symm) put) fun x ⟨xpc, xr, xm⟩ => ?_
  have framed : Scan.Framed w.mem x.mem S.b 8 := fun a n away => by
    rw [xm]
    exact versionBytes_frame _ _ a n fun i hi => Nat.le_trans (by decide) (away i hi)
  have stay {off : Nat} (fits : off + 8 ≤ 104) := desk.pen.buffer framed (off := off) (w := 8) fits
  have desk := desk.fill framed
  have method := desk.pen.method serves
  rw [wm] at stay
  have call := wireIndexCall (r := x.regs) (sp := (S.push 40).sp) (table := S.tab) (loaded desk)
    own.1 (o.read 104 (by decide)) o.aligned method.1 method.2 (by rw [xr]; exact w2)
    ((stay (off := 48) (by decide)).trans
      ((keep (off := 48) (by decide) (by decide)).trans (f48.trans asks.table)))
    (S.push 40).site
  refine Served.block (from_pc (xpc.trans (by rw [BitVec.add_assoc]; rfl)) call) fun y
    ⟨ypc, y1, y2, y27, y10, y11, y12, y13, ym⟩ => ?_
  have form : ShaReply.argument x.mem S.b 4 =
      Codec.encode (TxRead.input S.start row).prevout.vout := by
    refine SerializerWord.read32 ?_
    rw [xm]
    exact versionBytes_read _ _ _
  have four : (Codec.encode (TxRead.input S.start row).prevout.vout).length = 4 := by
    rw [← form]
    simp [ShaReply.argument]
  have src := desk.pen.source (l := 4) (by decide)
  refine desk.write (cap := 8) (input := Codec.encode (TxRead.input S.start row).prevout.vout)
    serves deep' le_rfl ypc (by rw [y1]; decide) y2
    (by rw [y27, xr, w27, v27])
    (y10.trans ((stay (off := 56) (by decide)).trans
      ((keep (off := 56) (by decide) (by decide)).trans (f56.trans asks.digest))))
    (by rw [y11, xr, w11]) (by rw [y12, four]; rfl) (by rw [y13, xr, w5]; rfl) (by omega) ym
    (by rw [four]; exact src.1) (by rw [four]; exact src.2) (by rw [four]; exact form)
    (by rw [List.length_append, size, four]; exact short)
    (by change 0 + S.kind.fee + S.kind.fee ≤ _; omega) fun z zpc z2 z27 z11 _ desk => ?_
  have ret := wireIndexReturn (r := z.regs) (s.regs 1) (loaded desk) own.1
    (by rw [z2]; exact desk.access) (by rw [z2]; exact desk.link) asks.even
  refine Served.block (from_pc (zpc.trans y1) ret) fun q ⟨qpc, q2, q27, q10, _, qm⟩ => .done ?_
  rw [List.append_assoc] at desk
  refine (Desk.finish pen (by rw [qm]; exact desk) (by omega) ⟨qpc, ?_, q27.trans z27⟩
    (q10.trans z11)).weaken (by change 0 + S.kind.fee + S.kind.fee ≤ _; omega)
  rw [q2, z2]
  exact (S.pop 40).symm

end BtcLean.Impl.ISA.RV64.Wire
