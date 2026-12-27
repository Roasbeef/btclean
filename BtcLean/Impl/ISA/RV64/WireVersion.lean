import BtcLean.Impl.ISA.RV64.ExecuteSerializerBase
import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionArgs
import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionCall
import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionStart
import BtcLean.Impl.ISA.RV64.WireLoop
import BtcLean.Impl.ISA.RV64.WireOpening
import BtcLean.Impl.ISA.RV64.WireTexts
import BtcLean.Impl.ISA.RV64.WireTx
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The start of the transaction serializer on RV64

  btcEncode saves its arguments and writes the version. The encoding without
  witness data has no marker.

  Checked claims:
  * Every run from the entry reaches the input count with the version written.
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
  {tx : Word} {e : Nat} {s : State} {m heap : Memory} {sp : Word}

private theorem frame_stores (link table receiver ptr : Word) :
    Changes (zone sp 112 56) m (versionFrame m sp link table receiver ptr) := by
  unfold versionFrame
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem arg_stores (table receiver ptr : Word) :
    Changes (zone sp 112 56) m (versionArgs m sp tx table receiver ptr) := by
  unfold versionArgs
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem saved_link (link table receiver ptr : Word) :
    readLE (versionFrame m sp link table receiver ptr) sp 8 = link := by
  have h : readLE (versionFrame m sp link table receiver ptr) (sp + 0) 8 = link := by
    dsimp only [versionFrame]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

private theorem kept_link (table receiver ptr : Word) :
    readLE (versionArgs m sp tx table receiver ptr) sp 8 = readLE m sp 8 := by
  have h : readLE (versionArgs m sp tx table receiver ptr) (sp + 0) 8 = readLE m (sp + 0) 8 := by
    dsimp only [versionArgs]
    simp (disch := decide) only [DisjointRead.read_field]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

private theorem read_one (a : Word) : readLE (storeLE 4 m a 1) a 4 = 1 := by
  have start (x : Word) : a + x - a = x := by rw [BitVec.add_comm a, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, start, ↓reduceIte]

private theorem saved_args : Args S tx (versionArgs m S.sp tx S.tab S.d S.b) := by
  constructor
  case mode =>
    dsimp only [versionArgs]
    simp (disch := decide) only [DisjointRead.read_field, read_one]
  all_goals
    dsimp only [versionArgs]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- Every run from the entry writes the version and reaches the input count. -/
theorem version_run (pen : Pen p H S 64 msg s.mem) (pc : s.pc = btcdRV64TxEncodeBodyBase)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g)
    (serves : S.Serves p lib H e) (plain : S.kind = .digest)
    (deep : e + 112 ≤ S.depth) (code : ∀ t ∈ bodies, Linked p S.I S.start t)
    (whole : Tx p S tx) (body : s.regs 10 = tx)
    (table : s.regs 11 = S.tab) (digest : s.regs 12 = S.d) (protocol : s.regs 13 = 0)
    (mode : s.regs 14 = 1) (buffer : s.regs 15 = S.b) (len : s.regs 16 = 8)
    (cap : s.regs 17 = 8) (short : msg.length < 2 ^ 60) :
    Served p lib (fun t => t.pc = btcdRV64TxEncodeBodyBase + 234 ∧
      Hold p H (S.push 112) (s.regs 1) s.mem tx
        (msg ++ Codec.encode (TxRead.body S.start tx).version) t) s := by
  have own := code (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody) (by simp [bodies, texts])
  have fee := Sink.free plain
  have o := pen.opens (k := 112) (n := 56) stack thread own.1 (by omega) (by omega) rfl le_rfl
  have loaded {m : Memory} {out : List UInt8}
      (h : Desk p H (S.push 112) 112 56 (s.regs 1) s.mem 0 out m) := own.now h.pen.frame
  have first := serializerStartVersion (r := s.regs) (own.now pen.frame) own.1
    (o.safe 176 (by decide)) (o.write 176 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc pc first) fun t
    ⟨tpc, t2, t27, t10, t11, t12, t13, t14, t15, t16, t17, tm⟩ => ?_
  have desk : Desk p H (S.push 112) 112 56 (s.regs 1) s.mem 0 msg t.mem :=
    .start o.pen (by rw [tm]; exact frame_stores _ _ _ _) (by rw [tm]; exact saved_link _ _ _ _)
  have args := serializerVersionArgs (r := t.regs) (sp := (S.push 112).sp) (loaded desk) own.1
    (o.safe 176 (by decide)) (o.write 176 (by decide)) o.aligned t2 (t13.trans protocol)
    (t14.trans mode) (t16.trans len) (t17.trans cap)
  refine Served.block (from_pc tpc args) fun u ⟨upc, u2, u27, u10, u11, u12, u15, u17, um⟩ => ?_
  rw [t10, body, t11, table, t12, digest, t15, buffer] at um
  have desk := desk.store (heap := u.mem) (by rw [um]; exact arg_stores _ _ _)
    (by rw [um]; exact kept_link _ _ _)
  have args : Args (S.push 112) tx u.mem := um ▸ saved_args
  have head := whole.spans.header.field 0 4 (by decide)
  rw [BitVec.add_zero] at head
  have row := whole.lined.header
  have number : (readLE u.mem (u.regs 10) 4).truncate 32 =
      (TxRead.body S.start tx).version.toBitVec := by
    rw [u10, t10, body, desk.pen.frame.read (head.mono fun _ h => h.2)]
    exact low_word _ _
  have near : DisjointRead S.b 4 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size :=
    fun i hi => Nat.le_trans (by decide) (o.away i hi)
  have put := serializerVersionBytes (r := u.regs) (loaded desk) own.1
    (by rw [u15, t15, buffer]; exact near)
    (by
      rw [u15, t15, buffer]
      exact ⟨by have := pen.buf.write.1; omega, fun i hi => pen.buf.write.2 i (by omega)⟩)
    (by rw [u15, t15, buffer]; exact pen.lined)
    (by rw [u10, t10, body]; exact ⟨by omega, head.mono fun _ h => h.1⟩) number
  refine Served.block (from_pc upc put) fun v ⟨vpc, v2, v27, v11, v12, v15, v17, vm⟩ => ?_
  rw [u15, t15, buffer] at vm
  have framed : Scan.Framed u.mem v.mem S.b 8 := fun a n away => by
    rw [vm]
    exact versionBytes_frame _ _ a n fun i hi => Nat.le_trans (by decide) (away i hi)
  have args := args.kept fun off w _ fits => desk.pen.buffer framed fits
  have desk := desk.fill framed
  have method := desk.pen.method serves
  have call := serializerVersionCall (r := v.regs) (loaded desk) own.1
    (by rw [v11, u11, t11, table]; exact method.1) (by rw [v11, u11, t11, table]; exact method.2)
    (S.push 112).site
  refine Served.block (from_pc vpc call) fun w ⟨wpc, w1, w2, w27, _, w10, w11, w12, w13, wm⟩ => ?_
  have form : ShaReply.argument v.mem S.b 4 =
      Codec.encode (TxRead.body S.start tx).version := by
    refine SerializerWord.read32 ?_
    rw [vm]
    exact versionBytes_read _ _ _
  have four : (Codec.encode (TxRead.body S.start tx).version).length = 4 :=
    encodeBitVecLE_length 4 _
  have src := desk.pen.source (l := 4) (by decide)
  refine desk.write (cap := 8) (input := Codec.encode (TxRead.body S.start tx).version) serves
    (by change _ ≤ S.depth - 112; omega) (by decide) wpc (by rw [w1]; decide)
    (w2.trans (v2.trans u2)) (w27.trans (v27.trans (u27.trans (t27.trans thread))))
    (w10.trans (v12.trans (u12.trans (t12.trans digest))))
    (w11.trans (v15.trans (u15.trans (t15.trans buffer)))) (by rw [w12, four]; rfl)
    (by rw [w13, v17, u17]; rfl) (by omega) wm (by rw [four]; exact src.1)
    (by rw [four]; exact src.2) (by rw [four]; exact form)
    (Sink.wide plain (by rw [four]; omega))
    (by change 0 + S.kind.fee ≤ _; omega) fun x xpc x2 x27 x11 effect after => ?_
  have args := args.kept fun off w high fits =>
    desk.hold effect (off := off) (w := w) (by omega) fits
  have desk := after
  rw [show 0 + (S.push 112).kind.fee = 0 from (Nat.zero_add _).trans fee] at desk
  have base := serializerBase (r := x.regs) (sp := (S.push 112).sp) (loaded desk) own.1
    (o.read 176 (by decide)) o.aligned x2 ((o.safe 176 (by decide)).storeField 96 8 (by decide))
    (o.write 176 (by decide)) x11 (by rw [args.mode]; rfl)
  refine Served.block (from_pc (xpc.trans w1) base) fun y ⟨ypc, y2, y27, ym⟩ => .done ⟨ypc, ?_⟩
  have zero : Scan.Framed x.mem y.mem (S.push 112).sp 112 := by
    rw [ym]
    apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  refine ⟨y2, y27.trans x27, args.kept fun off w high fits => above zero (by omega) (by omega), ?_,
    desk.store (by rw [ym]; exact spill _ _ (by decide) _ .refl) ?_⟩
  · rw [ym]
    exact Scan.read_eight _ _ _
  have link : readLE y.mem ((S.push 112).sp + 0) 8 = readLE x.mem ((S.push 112).sp + 0) 8 := by
    rw [ym]
    simp (disch := decide) only [DisjointRead.read_field]
  rwa [show (S.push 112).sp + 0 = (S.push 112).sp from BitVec.add_zero _] at link

end BtcLean.Impl.ISA.RV64.Wire
