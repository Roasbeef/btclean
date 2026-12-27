import BtcLean.Impl.ISA.CompactHuge
import BtcLean.Impl.ISA.RV64.ExecuteCompactHugeFill
import BtcLean.Impl.ISA.RV64.WireOpening
import BtcLean.Impl.ISA.RV64.WireTexts

/-!
  # WriteVarIntBuf on RV64 for counts of 2^32 and more

  The routine sends the marker first. Then it reuses the buffer for the eight
  bytes of the count and sends them with a second call.

  Checked claims:
  * Every run from the size tests appends the nine bytes of the count and
    returns a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {n e fee : Nat} {s t : State}

private theorem spills (m : Memory) (sp : Word) (r : Nat → Word) :
    Changes (zone sp 40 56) m (compactSpills m sp r) := by
  unfold compactSpills
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem fields (m : Memory) (sp : Word) (r : Nat → Word) :
    let out := compactSpills m sp r
    readLE out (sp + 0) 8 = readLE m (sp + 0) 8 ∧ readLE out (sp + 48) 8 = r 10 ∧
      readLE out (sp + 56) 8 = r 11 ∧ readLE out (sp + 72) 8 = r 13 ∧
      readLE out (sp + 80) 8 = r 14 ∧ readLE out (sp + 88) 8 = r 15 ∧
      readLE out (sp + 96) 8 = r 16 := by
  dsimp only [compactSpills]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

private theorem tag_frame (m : Memory) (b : Word) : Scan.Framed m (storeLE 1 m b (-1)) b 8 :=
  fun _ _ gap => DisjointRead.read_store (fun i hi => Nat.le_trans (by decide) (gap i hi)) _ _

private theorem tag_bytes (m : Memory) (b : Word) :
    ShaReply.argument (storeLE 1 m b (-1)) b (word 1) = [0xff] := by
  change [UInt8.ofBitVec (storeLE 1 m b (-1) (b + word 0))] = [0xff]
  rw [show b + word 0 = b from BitVec.add_zero _]
  simp [storeLE]

/-- Every run from the size tests appends a count of 2^32 or more. -/
theorem huge_run (pen : Pen p H S 64 msg s.mem) (o : Opening p H S 40 56
      btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf msg s)
    (serves : S.Serves p lib H e) (deep : e + 40 ≤ S.depth)
    (code : ∀ t ∈ bodies, Linked p S.I S.start t) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (desk : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem 0 msg t.mem)
    (pc : t.pc = btcdRV64WriteVarIntBufBase + 62) (stack : t.regs 2 = (S.push 40).sp)
    (thread : t.regs 27 = S.g) (table : t.regs 10 = S.tab) (digest : t.regs 11 = S.d)
    (count : t.regs 13 = word n) (lo : 2 ^ 32 ≤ n) (hi : n < 2 ^ 64) (buffer : t.regs 14 = S.b)
    (len : t.regs 15 = 8) (cap : t.regs 16 = 8)
    (short : S.kind.Fits (msg ++ CompactSize.encode (UInt64.ofNat n)).length)
    (cash : 2 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H S 56 (2 * S.kind.fee) (msg ++ CompactSize.encode (UInt64.ofNat n)) s)
      t := by
  have own := code (btcdRV64WriteVarIntBufBase, btcdRV64WriteVarIntBuf) (by simp [bodies, texts])
  have deep' : e ≤ (S.push 40).depth := by change e ≤ S.depth - 40; omega
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem c out m) := own.now h.pen.frame
  have test := compactHugeTest (r := t.regs) (loaded desk) own.1 (o.safe 104 (by decide))
    (o.write 104 (by decide)) o.aligned stack
    (by rw [count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]; exact lo) len
  refine Served.block (from_pc pc test) fun u ⟨upc, u2, u27, u10, u11, u14, u16, um⟩ => ?_
  obtain ⟨f0, f48, f56, f72, f80, f88, f96⟩ := fields t.mem (S.push 40).sp t.regs
  rw [← um] at f0 f48 f56 f72 f80 f88 f96
  rw [show (S.push 40).sp + 0 = (S.push 40).sp from BitVec.add_zero _] at f0
  have desk := desk.store (by rw [um]; exact spills _ _ _) f0
  have framed := tag_frame u.mem S.b
  have stay {off : Nat} (fits : off + 8 ≤ 104) := desk.pen.buffer framed (off := off) (w := 8) fits
  have after := desk.fill framed
  have method := after.pen.method serves
  have call := compactHugeTag (r := u.regs) (loaded desk) own.1
    (by rw [u14, buffer]; exact o.away) (by rw [u14, buffer]; exact pen.buf.write)
    (by rw [u14, buffer]; exact pen.lined) (by rw [u10, table]; exact method.1)
    (by rw [u10, table, u14, buffer]; exact method.2) (S.push 40).site
  refine Served.block (from_pc upc call) fun v ⟨vpc, v1, v2, v27, v10, v11, v12, v13, vm⟩ => ?_
  rw [u14, buffer] at vm
  have src := after.pen.source (l := 1) (by decide)
  refine after.write (cap := 8) (input := [0xff]) serves deep' le_rfl vpc
    (by rw [v1]; decide) (v2.trans u2) (v27.trans (u27.trans thread))
    (v10.trans (u11.trans digest)) (v11.trans (u14.trans buffer)) v12
    (by rw [v13, u16, cap]; rfl) (by decide) vm src.1 src.2 (tag_bytes _ _)
    (short.le (by
      rw [List.length_append, SerializerCompact.huge lo hi, List.length_append]
      omega)) (by change 0 + S.kind.fee ≤ _; omega) fun w wpc w2 w27 w11 effect desk => ?_
  have keep {off : Nat} (high : 40 ≤ off) (fits : off + 8 ≤ 104) :=
    (after.hold effect (off := off) (w := 8) (by omega) fits).trans (stay fits)
  have fill := compactHugeFill (r := w.regs) (b := S.b) (v := word n) (loaded desk) own.1
    (o.read 104 (by decide)) o.aligned w2 w11 o.away pen.buf.write pen.lined
    ((keep (off := 72) (by decide) (by decide)).trans (f72.trans count))
    ((keep (off := 88) (by decide) (by decide)).trans (f88.trans len))
    ((keep (off := 80) (by decide) (by decide)).trans (f80.trans buffer))
  refine Served.block (from_pc (wpc.trans v1) fill) fun x ⟨xpc, x2, x27, x6, x11, xm⟩ => ?_
  have framed : Scan.Framed w.mem x.mem S.b 8 := by
    rw [xm]
    exact amountBytes_frame _ _
  have hold {off : Nat} (high : 40 ≤ off) (fits : off + 8 ≤ 104) :=
    (desk.pen.buffer framed (off := off) (w := 8) fits).trans (keep high fits)
  have desk := desk.fill framed
  have method := desk.pen.method serves
  have call := compactHugeCall (r := x.regs) (table := S.tab) (digest := S.d) (loaded desk) own.1
    (o.read 104 (by decide)) o.aligned x2
    ((hold (off := 48) (by decide) (by decide)).trans (f48.trans table))
    ((hold (off := 56) (by decide) (by decide)).trans (f56.trans digest)) method.1 method.2
    (S.push 40).site
  refine Served.block (from_pc xpc call) fun y ⟨ypc, y1, y2, y27, y10, y11, y12, y13, ym⟩ => ?_
  have room := y13.trans ((hold (off := 96) (by decide) (by decide)).trans (f96.trans cap))
  have eight : (Codec.encode (UInt64.ofNat n)).length = 8 := encodeBitVecLE_length 8 _
  have src := desk.pen.source (l := 8) le_rfl
  refine desk.write (cap := 8) (input := Codec.encode (UInt64.ofNat n)) serves deep' le_rfl ypc
    (by rw [y1]; decide) y2 (y27.trans (x27.trans w27)) y10 (y11.trans x11)
    (by rw [y12, x6, eight]; rfl) (by rw [room]; rfl) (by omega) ym
    (by rw [eight]; exact src.1) (by rw [eight]; exact src.2)
    (by
      rw [eight, xm]
      exact SerializerWord.read64 (amountBytes_read _ _ _))
    (by rwa [← List.length_append, List.append_assoc, ← SerializerCompact.huge lo hi])
    (by change 0 + S.kind.fee + S.kind.fee ≤ _; omega) fun z zpc z2 z27 z11 _ desk => ?_
  have ret := compactHugeReturn (r := z.regs) (s.regs 1) (loaded desk) own.1
    (by rw [z2]; exact desk.access) (by rw [z2]; exact desk.link) even
  refine Served.block (from_pc (zpc.trans y1) ret) fun q ⟨qpc, q2, q27, q10, _, qm⟩ => .done ?_
  rw [List.append_assoc, ← SerializerCompact.huge lo hi] at desk
  refine (Desk.finish pen (by rw [qm]; exact desk) (by omega) ⟨qpc, ?_, q27.trans z27⟩
    (q10.trans z11)).weaken (by change 0 + S.kind.fee + S.kind.fee ≤ _; omega)
  rw [q2, z2]
  exact (S.pop 40).symm

end BtcLean.Impl.ISA.RV64.Wire
