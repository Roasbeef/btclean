import BtcLean.Impl.ISA.RV64.ExecuteWireLength
import BtcLean.Impl.ISA.RV64.ExecuteWirePayload
import BtcLean.Impl.ISA.RV64.ExecuteWireVariableReturn
import BtcLean.Impl.ISA.RV64.ExecuteWireVariableStart
import BtcLean.Impl.ISA.RV64.WireCompact

/-!
  # WriteVarBytesBuf on RV64

  btcd writes every script as its length and its bytes. The length goes through
  WriteVarIntBuf, and the bytes go to the writer directly from the script.

  Checked claims:
  * Every run from the entry appends the CompactSize length and the bytes of
    the slice, and returns a nil error. The slice may be empty.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg input : List UInt8}
  {src : Word} {e fee : Nat} {s : State}

private theorem stores (m : Memory) (sp : Word) (r : Nat → Word) :
    Changes (zone sp 64 56) m (variableSaved m sp r) := by
  unfold variableSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem fields (m : Memory) (sp : Word) (r : Nat → Word) :
    let out := variableSaved m sp r
    readLE out (sp + 0) 8 = r 1 ∧ readLE out (sp + 72) 8 = r 10 ∧ readLE out (sp + 80) 8 = r 11 ∧
      readLE out (sp + 96) 8 = r 13 ∧ readLE out (sp + 104) 8 = r 14 ∧
      readLE out (sp + 112) 8 = r 15 := by
  dsimp only [variableSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- Every run from the entry appends the length and the bytes of the slice. -/
theorem bytes_run (pen : Pen p H S 64 msg s.mem) (asks : Asks S btcdRV64WriteVarBytesBufBase s)
    (serves : S.Serves p lib H e) (deep : e + 104 ≤ S.depth)
    (code : ∀ t ∈ bodies, Linked p S.I S.start t) (ptr : s.regs 13 = src)
    (size : s.regs 14 = word input.length) (enough : input.length ≤ (s.regs 15).toNat)
    (buffer : s.regs 16 = S.b) (len : s.regs 17 = 8) (cap : s.regs 8 = 8)
    (read : Span p.readable src input.length) (fixed : Span S.I src input.length)
    (bytes : ShaReply.argument S.start src (word input.length) = input)
    (legal : (s.regs 15).toNat < 2 ^ 63)
    (short : S.kind.Fits (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input).length)
    (cash : 3 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H S 56 (3 * S.kind.fee)
      (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input) s) s := by
  have small : input.length < 2 ^ 64 := by omega
  have own := code (btcdRV64WriteVarBytesBufBase, btcdRV64WriteVarBytesBuf)
      (by simp [bodies, texts])
  have o := pen.opening (k := 64) (n := 56) asks own.1 (by omega) (by omega) rfl le_rfl
  have loaded {m : Memory} {c : Nat} {out : List UInt8}
      (h : Desk p H (S.push 64) 64 56 (s.regs 1) s.mem c out m) := own.now h.pen.frame
  have first := variableStart (r := s.regs) (own.now pen.frame) own.1 (o.safe 128 (by decide))
    (o.write 128 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc asks.pc first) fun t
    ⟨tpc, t2, t27, t10, t11, t12, t14, t16, t17, t8, tm⟩ => ?_
  obtain ⟨f0, f72, f80, f96, f104, f112⟩ := fields s.mem (S.push 64).sp s.regs
  rw [← tm] at f0 f72 f80 f96 f104 f112
  have desk : Desk p H (S.push 64) 64 56 (s.regs 1) s.mem 0 msg t.mem :=
    .start o.pen (by rw [tm]; exact stores _ _ _)
      (by rwa [show (S.push 64).sp + 0 = (S.push 64).sp from BitVec.add_zero _] at f0)
  refine Served.block (from_pc tpc (variableLength (r := t.regs) (loaded desk) own.1)) fun u
    ⟨upc, u1, u2, u27, u10, u11, _, u13, u14, u15, u16, um⟩ => ?_
  refine (compact_run (S := S.push 64) (n := input.length) (msg := msg)
    (by rw [um]; exact desk.pen.less (by decide))
    ⟨upc, by rw [u1]; decide, u2.trans t2, u27.trans (t27.trans asks.thread),
      u10.trans (t10.trans asks.table), u11.trans (t11.trans asks.digest)⟩ serves
    (by change _ ≤ S.depth - 64; omega) code (u13.trans (t14.trans size)) small
    (u14.trans (t16.trans buffer)) (u15.trans (t17.trans len)) (u16.trans (t8.trans cap))
    (short.le (by rw [List.length_append (bs := input)]; omega)) (by
      rw [um]
      exact desk.room (by change 0 + 2 * S.kind.fee ≤ _; omega))).bind fun v wrote => ?_
  have keep {off : Nat} (high : 64 ≤ off) (fits : off + 8 ≤ 128) :=
    desk.keep wrote um (off := off) (l := 8) (by omega) fits
  have desk := desk.nest wrote um (by decide)
  have pay := variablePayload (r := v.regs) (table := S.tab) (sp := (S.push 64).sp)
    (loaded desk) own.1 (o.read 128 (by decide)) o.aligned (desk.pen.method serves).1
    (desk.pen.method serves).2 wrote.back.2.1 wrote.ok
    ((keep (off := 72) (by decide) (by decide)).trans (f72.trans asks.table)) (S.push 64).site
  refine Served.block (from_pc (wrote.back.1.trans u1) pay) fun x
    ⟨xpc, x1, x2, x27, x10, x11, x12, x13, xm⟩ => ?_
  have a10 := x10.trans ((keep (off := 80) (by decide) (by decide)).trans (f80.trans asks.digest))
  have a11 := x11.trans ((keep (off := 96) (by decide) (by decide)).trans (f96.trans ptr))
  have a12 := x12.trans ((keep (off := 104) (by decide) (by decide)).trans (f104.trans size))
  have a13 := x13.trans ((keep (off := 112) (by decide) (by decide)).trans f112)
  have value : (word input.length).toNat = input.length := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  refine desk.write (cap := (s.regs 15).toNat) (input := input) (legal := legal) serves
    (by change _ ≤ S.depth - 64; omega) (by decide) xpc (by rw [x1]; decide) x2
    (x27.trans wrote.back.2.2) a10 a11 a12 (by rw [a13]) enough xm
    (.input desk.pen.frame read fixed) (fun r mem i hi => (desk.pen.sink.owned r mem).apart _
    (fixed.2 i hi))
    (by
      rw [desk.pen.frame.argument (by rw [value]; exact fixed)]
      exact bytes)
    (by rwa [← List.length_append]) (by change 0 + 2 * S.kind.fee + S.kind.fee ≤ _; omega)
    fun w wpc w2 w27 w11 _ desk => ?_
  have ret := variableReturn (r := w.regs) (s.regs 1) (loaded desk) own.1
    (by rw [w2]; exact desk.access) (by rw [w2]; exact desk.link) asks.even
  refine Served.block (from_pc (wpc.trans x1) ret) fun y ⟨ypc, y2, y27, y10, _, ym⟩ => .done ?_
  refine (Desk.finish pen (by rw [ym]; exact desk) (by omega) ⟨ypc, ?_, y27.trans w27⟩
    (y10.trans w11)).weaken (by change 0 + 2 * S.kind.fee + S.kind.fee ≤ _; omega)
  rw [y2, w2]
  exact (S.pop 64).symm

end BtcLean.Impl.ISA.RV64.Wire
