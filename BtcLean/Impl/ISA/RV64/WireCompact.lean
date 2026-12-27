import BtcLean.Impl.ISA.RV64.ExecuteCompactArgument
import BtcLean.Impl.ISA.RV64.ExecuteCompactPrepare
import BtcLean.Impl.ISA.RV64.ExecuteCompactWideCall
import BtcLean.Impl.ISA.RV64.ExecuteCompactWideTest
import BtcLean.Impl.ISA.RV64.WireCompactHuge
import BtcLean.Impl.ISA.RV64.WireOpening
import BtcLean.Impl.ISA.RV64.WireTexts

/-!
  # WriteVarIntBuf on RV64

  btcd writes every count and every script length as a CompactSize integer. The
  routine builds the bytes in the shared buffer and passes them to the writer
  with one call. A count of 2^32 or more takes two calls.

  Checked claims:
  * Every run from the entry appends the CompactSize encoding of the count and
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
  {n e fee : Nat} {s : State}

/-- The prologue writes only the frame and the spill slots. -/
private theorem stores (m : Memory) (sp link tab d b : Word) :
    Changes (zone sp 40 56) m (compactSaved m sp link tab d b) := by
  unfold compactSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem saved_link (m : Memory) (sp link tab d b : Word) :
    readLE (compactSaved m sp link tab d b) sp 8 = link := by
  have h := (compactSaved_links m sp link tab d b).1
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

/-- Every run from the entry appends the CompactSize encoding of the count. -/
theorem compact_run (pen : Pen p H S 64 msg s.mem) (asks : Asks S btcdRV64WriteVarIntBufBase s)
    (serves : S.Serves p lib H e) (deep : e + 40 ≤ S.depth)
    (code : ∀ t ∈ bodies, Linked p S.I S.start t) (count : s.regs 13 = word n) (small : n < 2 ^ 64)
    (buffer : s.regs 14 = S.b) (len : s.regs 15 = 8) (cap : s.regs 16 = 8)
    (short : S.kind.Fits (msg ++ CompactSize.encode (UInt64.ofNat n)).length)
    (cash : 2 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H S 56 (2 * S.kind.fee) (msg ++ CompactSize.encode (UInt64.ofNat n)) s)
      s := by
  have own := code (btcdRV64WriteVarIntBufBase, btcdRV64WriteVarIntBuf) (by simp [bodies, texts])
  have o := pen.opening (k := 40) (n := 56) asks own.1 (by omega) (by omega) rfl le_rfl
  have value : (s.regs 13).toNat = n := by
    rw [count, word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  have deep' : e ≤ (S.push 40).depth := by change e ≤ S.depth - 40; omega
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem c out m) := own.now h.pen.frame
  by_cases near : n < 2 ^ 16
  · have prep := compactPrepare (r := s.regs) (own.now pen.frame) own.1 (o.safe 88 (by decide))
      (o.write 88 (by decide)) o.aligned o.top o.guard o.room (by rw [value]; exact near) len
    refine Served.block (from_pc asks.pc prep) fun t
      ⟨tpc, t2, t27, t10, t11, t13, t14, t16, tm⟩ => ?_
    have desk : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem 0 msg t.mem :=
      .start o.pen (by rw [tm]; exact stores _ _ _ _ _ _) (by rw [tm]; exact saved_link ..)
    have fill := compactFill (r := t.regs) (loaded desk) own.1
      (by rw [t14, buffer]; exact o.away) (by rw [t14, buffer]; exact pen.buf.write)
      (by rw [t14, buffer]; exact pen.lined) (t16.trans cap)
    rw [t13] at fill
    refine Served.block (from_pc tpc fill) fun u ⟨upc, u2, u27, u10, u11, u14, u16, um⟩ => ?_
    have desk := desk.fill (heap := u.mem) (by
      rw [um, t14, buffer]
      exact compactBytes_frame _ _)
    have method := desk.pen.method serves
    have call := compactCall (r := u.regs) (s.regs 13) (loaded desk) own.1
      (by rw [u10, t10, asks.table]; exact method.1) (by rw [u10, t10, asks.table]; exact method.2)
      (S.push 40).site
    refine Served.block (from_pc upc call) fun v
      ⟨vpc, v1, v2, v27, _, v10, v11, v12, v13, vm⟩ => ?_
    have form : ShaReply.argument u.mem S.b (compactLength (word n)) =
        CompactSize.encode (UInt64.ofNat n) := by
      rw [um, t14, buffer, count]
      exact compactArgument _ _ near
    have size := compactArgument_length near
    have bound := compactLength_bound (word n)
    have length : compactLength (word n) = word (CompactSize.encode (UInt64.ofNat n)).length := by
      rw [← form, ShaReply.argument, List.length_ofFn]
      simp
    have src := desk.pen.source (l := (CompactSize.encode (UInt64.ofNat n)).length) (by omega)
    refine desk.write (cap := 8) (input := CompactSize.encode (UInt64.ofNat n)) serves deep' le_rfl
      vpc (by rw [v1, compactLink]; split <;> decide) (v2.trans (u2.trans t2))
      (v27.trans (u27.trans (t27.trans asks.thread)))
      (v10.trans (u11.trans (t11.trans asks.digest)))
      (v11.trans (u14.trans (t14.trans buffer))) (by rw [v12, count, length])
      (by rw [v13, u16, t16, cap]; rfl) (by omega) vm src.1 src.2 (by rw [← length]; exact form)
      (by rwa [← List.length_append])
      (by change 0 + S.kind.fee ≤ _; omega) fun w wpc w2 w27 w11 _ desk => ?_
    have ret := compactReturn (r := w.regs) (s.regs 13) (s.regs 1) (loaded desk) own.1
      (by rw [w2]; exact desk.access) (by rw [w2]; exact desk.link) asks.even
    refine Served.block (from_pc (wpc.trans v1) ret) fun x ⟨xpc, x2, x27, x10, _, xm⟩ => .done ?_
    refine (Desk.finish pen (by rw [xm]; exact desk) (by omega) ⟨xpc, ?_, x27.trans w27⟩
      (x10.trans w11)).weaken (by change 0 + S.kind.fee ≤ _; omega)
    rw [x2, w2]
    exact (S.pop 40).symm
  have prep := compactStart (r := s.regs) (own.now pen.frame) own.1 (o.safe 88 (by decide))
    (o.write 88 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc asks.pc prep) fun t
    ⟨tpc, t2, t27, t10, t11, t13, t14, t15, t16, tm⟩ => ?_
  have desk : Desk p H (S.push 40) 40 56 (s.regs 1) s.mem 0 msg t.mem :=
    .start o.pen (by rw [tm]; exact stores _ _ _ _ _ _) (by rw [tm]; exact saved_link ..)
  rcases Nat.lt_or_ge n (2 ^ 32) with small | huge
  case inr =>
    exact huge_run pen o serves deep code asks.even desk tpc t2 (t27.trans asks.thread)
      (t10.trans asks.table) (t11.trans asks.digest) (t13.trans count) huge small
      (t14.trans buffer) (t15.trans len) (t16.trans cap) short cash
  have test := compactWideTest (r := t.regs) (loaded desk) own.1 (by rw [t13, value]; omega)
    (by rw [t13, value]; exact small) (t15.trans len)
  refine Served.block (from_pc tpc test) fun x
    ⟨xpc, x2, x27, x10, x11, x13, x14, x16, xm⟩ => ?_
  have desk := xm.symm ▸ desk
  have fill := compactWideFill (r := x.regs) (loaded desk) own.1
    (by rw [x14, t14, buffer]; exact o.away) (by rw [x14, t14, buffer]; exact pen.buf.write)
    (by rw [x14, t14, buffer]; exact pen.lined) (x16.trans (t16.trans cap))
  refine Served.block (from_pc xpc fill) fun u ⟨upc, u2, u27, u10, u11, u14, u16, um⟩ => ?_
  have form : ShaReply.argument u.mem S.b 5 = CompactSize.encode (UInt64.ofNat n) := by
    rw [um, x14, t14, x13, t13, buffer, count]
    exact compactWideArgument _ _ (by omega) small
  have desk := desk.fill (heap := u.mem) (by
    rw [um, x14, t14, buffer]
    exact compactFE_frame _ _)
  have method := desk.pen.method serves
  have call := compactWideCall (r := u.regs) (loaded desk) own.1
    (by rw [u10, x10, t10, asks.table]; exact method.1)
    (by rw [u10, x10, t10, asks.table]; exact method.2)
      (S.push 40).site
  refine Served.block (from_pc upc call) fun v
    ⟨vpc, v1, v2, v27, _, v10, v11, v12, v13, vm⟩ => ?_
  have length := compactWide_length (n := n) (by omega) small
  have src := desk.pen.source (l := (CompactSize.encode (UInt64.ofNat n)).length) (by omega)
  refine desk.write (cap := 8) (input := CompactSize.encode (UInt64.ofNat n)) serves deep' le_rfl
    vpc (by rw [v1]; decide) (v2.trans (u2.trans (x2.trans t2)))
    (v27.trans (u27.trans (x27.trans (t27.trans asks.thread))))
    (v10.trans (u11.trans (x11.trans (t11.trans asks.digest))))
    (v11.trans (u14.trans (x14.trans (t14.trans buffer)))) (by rw [v12, length]; rfl)
    (by rw [v13, u16, x16, t16, cap]; rfl) (by omega) vm src.1 src.2 (by rw [length]; exact form)
    (by rwa [← List.length_append])
    (by change 0 + S.kind.fee ≤ _; omega) fun w wpc w2 w27 w11 _ desk => ?_
  have ret := compactWideReturn (r := w.regs) (s.regs 1) (loaded desk) own.1
    (by rw [w2]; exact desk.access) (by rw [w2]; exact desk.link) asks.even
  refine Served.block (from_pc (wpc.trans v1) ret) fun y ⟨ypc, y2, y27, y10, _, ym⟩ => .done ?_
  refine (Desk.finish pen (by rw [ym]; exact desk) (by omega) ⟨ypc, ?_, y27.trans w27⟩
    (y10.trans w11)).weaken (by change 0 + S.kind.fee ≤ _; omega)
  rw [y2, w2]
  exact (S.pop 40).symm

end BtcLean.Impl.ISA.RV64.Wire
