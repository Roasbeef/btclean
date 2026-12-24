import BtcLean.Impl.ISA.RV64.ExecuteWireTagInspect
import BtcLean.Impl.ISA.RV64.ExecuteWireTagMethod
import BtcLean.Impl.ISA.RV64.ExecuteWireTagPointer
import BtcLean.Impl.ISA.RV64.ExecuteWireTagPrologue
import BtcLean.Impl.ISA.RV64.ExecuteWireTagRestore
import BtcLean.Impl.ISA.RV64.WirePut

/-!
  # The fast encoder of encoding/binary on RV64

  BinaryWrite uses this function for the four bytes of a UInt32.

  Checked claims:
  * Every run with a UInt32 value and the little-endian order writes the bytes
    of the value into the slice and returns to BinaryWrite.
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
  {top : Nat} {s : State} {m : Memory} {sp b : Word} {r : Nat → Word}

/-- The code of the fast encoder and of the method that it calls. -/
def fastTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BinaryFastBase, btcdRV64BinaryFast), (btcdRV64PutUint32Base, btcdRV64PutUint32)]

/-- The constants of BinaryWrite: the type descriptors of byte and uint32, and
the method table of the little-endian order. -/
def tagTables : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteTypeBase, btcdRV64ByteType), (btcdRV64Uint32TypeBase, btcdRV64Uint32Type),
    (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab)]

private theorem saved_stores : Changes (zone sp 184 56) m (fastSaved m sp r) := by
  unfold fastSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem spill_stores : Changes (zone sp 184 56) m (fastSpills m sp r) := by
  unfold fastSpills
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem saved : readLE (fastSaved m sp r) sp 8 = r 1 := by
  have h : readLE (fastSaved m sp r) (sp + 0) 8 = r 1 := by
    dsimp only [fastSaved]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

private theorem kept : readLE (fastSpills m sp r) sp 8 = readLE m sp 8 := by
  have h : readLE (fastSpills m sp r) (sp + 0) 8 = readLE m (sp + 0) 8 := by
    dsimp only [fastSpills]
    simp (disch := decide) only [DisjointRead.read_field]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

/-- The hash in the type descriptor of uint32. -/
theorem uint32_hash (h : Text.Mapped btcdRV64Uint32TypeBase btcdRV64Uint32Type m) :
    readLE m (btcdRV64Uint32TypeBase + 16) 4 = 0x16d806e3 :=
  (Text.readText (by decide +kernel) h 16 4 (by decide +kernel)).trans (by decide +kernel)

/-- The method table of the little-endian order names PutUint32. -/
theorem order_method (h : Text.Mapped btcdRV64LittleEndianITabBase btcdRV64LittleEndianITab m) :
    readLE m (btcdRV64LittleEndianITabBase + 32) 8 = btcdRV64PutUint32Base :=
  (Text.readText (by decide +kernel) h 32 8 (by decide +kernel)).trans (by decide +kernel)

/-- Every run from the call in BinaryWrite stores the bytes and returns. -/
theorem fast_run {v : UInt32} (line : Line p H S top msg s.mem)
    (pc : s.pc = btcdRV64BinaryFastBase) (link : s.regs 1 = btcdRV64BinaryWriteBase + 116)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g) (deep : 192 < S.depth) (fits : 64 ≤ top)
    (code : ∀ t ∈ fastTexts, Linked p S.I S.start t)
    (tables : ∀ t ∈ tagTables, Constant p S.I S.start t) (ptr : s.regs 10 = b)
    (len : s.regs 11 = 4) (order : s.regs 13 = btcdRV64LittleEndianITabBase)
    (object : s.regs 14 = btcdRV64ZeroBase) (type : s.regs 15 = btcdRV64Uint32TypeBase)
    (read : DataAccess p.readable (s.regs 16) 4)
    (away : DisjointRead (S.push 184).sp 248 (s.regs 16) 4)
    (value : (readLE s.mem (s.regs 16) 4).truncate 32 = v.toBitVec)
    (buf : GoOwned p H (S.area top) S.I b 4 s.mem) (gap : DisjointRead b 4 S.d 120) :
    Served p lib (fun t => t.pc = btcdRV64BinaryWriteBase + 116 ∧ t.regs 2 = S.sp ∧
      t.regs 27 = S.g ∧ ShaReply.argument t.mem b 4 = Codec.encode v ∧
      ShaStream.At t.mem S.d msg ∧
      GoEffect p writerAssert H S.sp [(S.d, 120), (b, 4), (S.sp + 8, 56)] 0 s.mem t.mem) s := by
  have own := code _ (.head _)
  have typ := tables (btcdRV64Uint32TypeBase, btcdRV64Uint32Type) (by simp [tagTables])
  have ord := tables (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab) (by simp [tagTables])
  have o := line.opens (k := 184) (n := 56) stack thread own.1 (by omega) (by omega) rfl fits
  have first := wireTagPrologue (r := s.regs) (own.now line.frame) own.1 (o.safe 248 (by decide))
    (o.write 248 (by decide)) o.aligned o.top o.guard
    (line.lower (l := 56) stack thread (by omega))
  refine Served.block (from_pc pc first) fun t
    ⟨tpc, t2, t27, t10, t11, t12, t13, t14, t15, t16, tm⟩ => ?_
  have mine : GoOwned p H ((S.push 184).area (184 + 8 + 56)) S.I b 4 s.mem :=
    buf.callee line.frame (by change 184 + (S.depth - 184) ≤ S.depth; omega)
      (by change 248 ≤ 184 + top; omega)
  have bench : Bench p H (S.push 184) 184 56 [(b, 4)] (s.regs 1) s.mem 0 msg t.mem :=
    .start o.line (fun o one => by obtain rfl := List.mem_singleton.mp one; exact mine)
      (by rw [tm]; exact saved_stores) (by rw [tm]; exact saved)
  have look := wireTagInspect (r := t.regs) (own.now bench.frame) own.1 (o.safe 248 (by decide))
    (o.write 248 (by decide)) o.aligned t2 (t15.trans type)
  refine Served.block (from_pc tpc look) fun u ⟨upc, ur, um⟩ => ?_
  have bench := bench.store (heap := u.mem) (by rw [um]; exact spill_stores)
    (by rw [um]; exact kept)
  have pick := wireTagSelect (r := u.regs) (own.now bench.frame) own.1
    (by rw [ur]; exact t15.trans type) ⟨by decide, typ.1.field 16 4 (by decide)⟩
    (uint32_hash (typ.now bench.frame))
  refine Served.block (from_pc upc pick) fun v'
    ⟨vpc, v5, v2, v27, v10, v11, v12, v13, v14, v15, v16, vm⟩ => ?_
  rw [← vm] at bench
  have pick := wireTagRange (r := v'.regs) (own.now bench.frame) own.1 v5
  refine Served.block (from_pc vpc pick) fun w
    ⟨wpc, w5, w2, w27, w10, w11, w12, w13, w14, w15, w16, wm⟩ => ?_
  rw [← wm] at bench
  have pick := wireTagPointer (r := w.regs) (own.now bench.frame) own.1
    (by rw [w15, v15, ur, t15, type]) w5
  refine Served.block (from_pc wpc pick) fun x
    ⟨xpc, x2, x27, x10, x11, x12, x13, x14, x16, xm⟩ => ?_
  rw [← xm] at bench
  have r2 : x.regs 2 = (S.push 184).sp := by rw [x2, w2, v2, ur, t2]
  have r27 : x.regs 27 = S.g := by rw [x27, w27, v27, ur, t27, thread]
  have r10 : x.regs 10 = b := by rw [x10, w10, v10, ur, t10, ptr]
  have r11 : x.regs 11 = 4 := by rw [x11, w11, v11, ur, t11, len]
  have r13 : x.regs 13 = btcdRV64LittleEndianITabBase := by rw [x13, w13, v13, ur, t13, order]
  have r14 : x.regs 14 = btcdRV64ZeroBase := by rw [x14, w14, v14, ur, t14, object]
  have r16 : x.regs 16 = s.regs 16 := by rw [x16, w16, v16, ur, t16]
  have same : readLE x.mem (s.regs 16) 4 = readLE s.mem (s.regs 16) 4 := by
    rw [xm, wm, vm, um]
    refine (fastSpills_frame _ _ ?_).trans ?_
    · exact away.storeField 192 40 (by decide)
    rw [tm]
    exact fastSaved_frame _ _ away
  have call := wireTagMethod (r := x.regs) (own.now bench.frame) own.1 (by rw [r16]; exact read)
    (by rw [r13]; exact ⟨by decide, ord.1.field 32 8 (by decide)⟩)
    (by rw [r13]; exact order_method (ord.now bench.frame))
  refine Served.block (from_pc xpc call) fun y
    ⟨ypc, y1, y2, y27, y10, y11, y12, _, y14, ym⟩ => ?_
  rw [← ym] at bench
  refine (put_run (S := S.push 184) (v := v) bench.toLine ypc y1 (y2.trans r2) (y27.trans r27)
    (by change 8 < S.depth - 184; omega) (by decide) (code _ (.tail _ (.head _))) (y10.trans r14)
    (y11.trans r10) (y12.trans r11) (by rw [y14, r16, same]; exact value)
    (bench.extra _ (.head _)) gap).bind fun z ⟨zpc, z2, z27, bytes, stream, effect⟩ => ?_
  have bench := bench.step effect (fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    rcases mem with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨8, rfl, le_rfl, by dsimp only; decide⟩)) stream
  have back := wireTagRestore (r := z.regs) (own.now bench.frame) own.1
    (by rw [z2]; exact bench.access) (by rw [z2]; exact bench.link.trans link)
  refine Served.block (from_pc zpc back) fun q ⟨qpc, q2, q27, qm⟩ => .done ?_
  rw [qm]
  refine ⟨qpc, ?_, q27.trans z27, bytes, stream, lift_zone line.frame bench.effect (by omega)⟩
  rw [q2, z2]
  exact (S.pop 184).symm

end BtcLean.Impl.ISA.RV64.Wire
