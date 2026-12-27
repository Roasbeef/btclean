import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeCall
import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeSave
import BtcLean.Impl.ISA.RV64.ExecuteWireTagCall
import BtcLean.Impl.ISA.RV64.ExecuteWireTagReturn
import BtcLean.Impl.ISA.RV64.HashDriverRun
import BtcLean.Impl.ISA.RV64.WireEncode
import BtcLean.Impl.ISA.RV64.WireTag
import BtcLean.Impl.ISA.TaprootSeat

/-!
  # The callback of calcSignatureHash on RV64

  DoubleHashRaw calls this closure with the digest as an io.Writer. The closure
  captures the edited transaction and the hash type.

  Checked claims:
  * Every run appends the stripped serialization of the transaction and the four
    bytes of the hash type to the digest. The driver of the double hash asks for
    exactly this property.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer Sink)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {e fee depth : Nat} {s : State} {m : Memory} {sp tx c : Word} {I : Word → Prop}
  {start : Memory}

/-- The code of the closure and of all functions that it calls. -/
def closureTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64CalcSignatureHashFuncBase, btcdRV64CalcSignatureHashFunc),
    (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline),
    (btcdRV64PutUint32Base, btcdRV64PutUint32)] ++
  encodeTexts ++ tagTexts

/-- The constants of the closure: the type descriptors of byte and uint32, and
the method table of the little-endian order. -/
def closureTables : List (Word × Array (BitVec 8)) :=
  (btcdRV64Uint32TypeBase, btcdRV64Uint32Type) :: tagTables

/-- The closure has what binary.Write needs. -/
private theorem tags (code : ∀ t ∈ closureTexts, Linked p I start t)
    (tables : ∀ t ∈ closureTables, Constant p I start t) :
    Tags p I start ∧ Integer.Loaded .uint32 p I start :=
  ⟨⟨fun t mem => code t (List.mem_append_right _ mem), fun t mem => tables t (.tail _ mem)⟩,
    code _ (.tail _ (.tail _ (.head _))), tables _ (.head _), nofun⟩

private theorem saved_stores (link table ptr : Word) :
    Changes (zone sp 64 16) m (encodeSaved m sp link table ptr) := by
  have first := spill (k := 64) (n := 16) (sp := sp) (m := m) 0 8 (by decide) link .refl
  rw [show sp + 0 = sp from BitVec.add_zero _] at first
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ first

private theorem saved_fields (link table ptr : Word) :
    let out := encodeSaved m sp link table ptr
    readLE out sp 8 = link ∧ readLE out (sp + 72) 8 = table ∧ readLE out (sp + 80) 8 = ptr := by
  have eq : encodeSaved m sp link table ptr =
      storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 80) ptr) (sp + 72) table := by
    rw [show sp + 0 = sp from BitVec.add_zero _]
    rfl
  dsimp only
  rw [eq]
  refine ⟨?_, by simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]⟩
  have h : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 80) ptr) (sp + 72)
      table) (sp + 0) 8 = link := by
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h ⊢

/-- A store to one of the two slots of the hash type. -/
private theorem mode_fields {off : Word} (place : off = 56 ∨ off = 60) (v : Word) :
    let out := storeLE 4 m (sp + off) v
    readLE out sp 8 = readLE m sp 8 ∧ readLE out (sp + 72) 8 = readLE m (sp + 72) 8 ∧
      readLE out (sp + 80) 8 = readLE m (sp + 80) 8 ∧
      (readLE out (sp + off) 4).truncate 32 = v.truncate 32 := by
  have link : readLE (storeLE 4 m (sp + off) v) (sp + 0) 8 = readLE m (sp + 0) 8 := by
    rcases place with rfl | rfl <;> simp (disch := decide) only [DisjointRead.read_field]
  rw [show sp + 0 = sp from BitVec.add_zero _] at link
  refine ⟨link, ?_, ?_, ?_⟩
  · rcases place with rfl | rfl <;> simp (disch := decide) only [DisjointRead.read_field]
  · rcases place with rfl | rfl <;> simp (disch := decide) only [DisjointRead.read_field]
  rw [slot_four]
  bv_decide

/-- Every run of the closure from its entry writes the message of the sighash. -/
theorem closure_run {hashType : UInt32} (line : Line p H S 24 msg s.mem)
    (pc : s.pc = btcdRV64CalcSignatureHashFuncBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g) (serves : S.Serves p lib H e)
    (plain : S.kind = .digest) (pool : Pool p lib H e) (deep : e + 520 ≤ S.depth)
    (code : ∀ t ∈ closureTexts, Linked p S.I S.start t)
    (tables : ∀ t ∈ closureTables, Constant p S.I S.start t)
    (cell : Span p.readable btcdRV64BinarySerializer 8 ∧ Span S.I btcdRV64BinarySerializer 8)
    (whole : Tx p S tx) (table : s.regs 10 = S.tab) (digest : s.regs 11 = S.d)
    (closure : (s.regs 26).toNat % 8 = 0 ∧ Span p.readable (s.regs 26) 20 ∧
      Span S.I (s.regs 26) 20)
    (captured : readLE S.start (s.regs 26 + 8) 8 = tx ∧
      (readLE S.start (s.regs 26 + 16) 4).truncate 32 = hashType.toBitVec)
    (room : H.charge 8 + H.charge 4 ≤ H.room s.mem) (short : msg.length < 2 ^ 59) :
    Served p lib (Sent p H S 16 (H.charge 8 + H.charge 4)
      (msg ++ Codec.encode (TxRead.body S.start tx) ++ Codec.encode hashType) s) s := by
  have own := code _ (.head _)
  have fee : S.kind.fee = 0 := Sink.free plain
  have jump := code (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline)
    (by simp [closureTexts])
  have o := line.opens (k := 64) (n := 16) stack thread own.1 (by omega) (by omega) rfl le_rfl
  have first := encodeSave (r := s.regs) (own.now line.frame) own.1 (o.safe 88 (by decide))
    (o.write 88 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc pc first) fun t ⟨tpc, t2, t27, t10, t11, t26, tm⟩ => ?_
  obtain ⟨f0, f72, f80⟩ := saved_fields (m := s.mem) (sp := (S.push 64).sp) (s.regs 1) (s.regs 10)
    (s.regs 11)
  rw [← tm] at f0 f72 f80
  have bench : Bench p H (S.push 64) 64 16 [] (s.regs 1) s.mem 0 msg t.mem :=
    .start o.line nofun nofun
      (by rw [tm]; exact saved_stores _ _ _) f0
  have call := encodeCall (r := t.regs) (own.now bench.frame) own.1 (o.safe 88 (by decide))
    (o.write 88 (by decide)) o.aligned t2
    (by rw [t26]; exact Spend.rvSlot closure.2.1 closure.1 (by decide) (by decide) (by decide))
    (by rw [t26]; exact Spend.rvSlot closure.2.1 closure.1 (by decide) (by decide) (by decide))
  refine Served.block (from_pc tpc call) fun u
    ⟨upc, u1, u10, u11, u12, u13, u14, u2, u27, um⟩ => ?_
  rw [t26] at u10 um
  have source : readLE t.mem (s.regs 26 + 8) 8 = tx :=
    (bench.frame.read (closure.2.2.field 8 8 (by decide))).trans captured.1
  have mode : (readLE t.mem (s.regs 26 + 16) 4).truncate 32 = hashType.toBitVec :=
    (congrArg (BitVec.truncate 32) (bench.frame.read (closure.2.2.field 16 4 (by decide)))).trans
      captured.2
  obtain ⟨g0, g72, g80, g56⟩ := mode_fields (m := t.mem) (sp := (S.push 64).sp) (off := 56)
    (.inl rfl) (readLE t.mem (s.regs 26 + 16) 4)
  rw [← um] at g0 g72 g80 g56
  have bench := bench.store (heap := u.mem) (by rw [um]; exact spill _ _ (by decide) _ .refl) g0
  have inner : Tx p (S.push 64) tx := ⟨whole.spans, whole.lined, whole.full, whole.short⟩
  refine (encode_run (S := S.push 64) (bench.toLine.less (by decide)) upc (by rw [u1]; decide) u2
    (by rw [u27, t27, thread]; rfl) serves plain pool (by change _ ≤ S.depth - 64; omega)
    (fun q mem => code q (List.mem_append_left _ (List.mem_append_right _ mem)))
    (tables _ (.tail _ (.head _))) cell inner (u10.trans source) (u11.trans (t10.trans table))
    (u12.trans (t11.trans digest)) u13 u14 (by have := bench.effect.grown.room; omega)
    short).bind fun v sent => ?_
  have ⟨⟨vpc, v2, v27⟩, ok, _, _⟩ := sent
  have slot {off w : Nat} (high : 40 ≤ off) (fits : off + w ≤ 88) :=
    bench.spared sent rfl (off := off) (l := w) high fits
  have k56 := (congrArg (BitVec.truncate 32) (slot (off := 56) (w := 4) (by decide)
    (by decide))).trans (g56.trans mode)
  have k72 := (slot (off := 72) (w := 8) (by decide) (by decide)).trans (g72.trans f72)
  have k80 := (slot (off := 80) (w := 8) (by decide) (by decide)).trans (g80.trans f80)
  have bench := bench.sent sent rfl (by decide)
  have call := wireTagCall (r := v.regs) (sp := (S.push 64).sp) (own.now bench.frame) own.1
    (o.safe 88 (by decide)) (jump.now bench.frame) jump.1
    (codeAway (o.write 88 (by decide)) jump.1.2) (o.read 88 (by decide)) (o.write 88 (by decide))
    o.aligned v2 ok
  refine Served.block (from_pc (vpc.trans u1) call) fun w
    ⟨wpc, w1, w2, w27, w10, w11, w12, w13, w14, w15, wm⟩ => ?_
  obtain ⟨h0, _, _, h60⟩ := mode_fields (m := v.mem) (sp := (S.push 64).sp) (off := 60)
    (.inr rfl) (readLE v.mem ((S.push 64).sp + 56) 4)
  rw [← wm] at h0 h60
  have bench := bench.store (heap := w.mem) (by rw [wm]; exact spill _ _ (by decide) _ .refl) h0
  have ⟨tagged, loaded⟩ := tags code tables
  have source : Source p H ((S.push 64).area 56) w.mem ((S.push 64).sp + word 60) 4 :=
    .slot bench.frame le_rfl (by decide) (show 60 + 4 ≤ 88 by decide)
  have lined := (bench.toLine.held (L := ⟨64, 16⟩)).kept.lined 60 4 (by decide) rfl (by decide)
    (by decide)
  refine (tag_run (S := S.push 64) (n := .uint32) (ptr := (S.push 64).sp + word 60)
    (bench.toLine.less (by decide)) ⟨wpc, w2, w27.trans v27⟩ (by rw [w1]; decide) serves pool tagged
    loaded (code _ (by simp [closureTexts, encodeTexts, borrowTexts]))
    (by change e + 208 ≤ S.depth - 64 ∧ 400 ≤ S.depth - 64; omega)
    ⟨w10.trans (k72.trans table), w11.trans (k80.trans digest), w12, w13, w14, w15⟩ source lined
    rfl (by
      have := whole.short
      rw [List.length_append]
      exact Sink.wide plain (by
        change _ + (Codec.encode (TxRead.body S.start tx)).length + 4 < _
        omega)) (by
      have := bench.effect.grown.room
      have less : (S.push 64).kind.fee = 0 := fee
      change H.charge 4 + _ ≤ _
      omega)).bind fun x sent => ?_
  have ⟨⟨xpc, x2, x27⟩, ok, _, _⟩ := sent
  have bench := bench.sent sent rfl (by decide)
  have back := wireTagReturn (r := x.regs) (s.regs 1) (own.now bench.frame) own.1
    (by rw [x2]; exact bench.access) (by rw [x2]; exact bench.link) even ok
  refine Served.block (from_pc (xpc.trans w1) back) fun y ⟨ypc, y2, y27, y10, _, ym⟩ => .done ?_
  rw [← ym] at bench
  have number : Integer.uint32.encode (readLE w.mem ((S.push 64).sp + word 60) 4) =
      Codec.encode hashType := Integer.encode_word rfl (h60.trans k56)
  change Bench p H (S.push 64) 64 16 [] _ _ _ (msg ++ Codec.encode (TxRead.body S.start tx) ++
    Integer.uint32.encode (readLE w.mem ((S.push 64).sp + word 60) 4)) _ at bench
  rw [number] at bench
  exact (bench.weaken (more := H.charge 8 + H.charge 4) (by
    have less : (S.push 64).kind.fee = 0 := fee
    change 0 + H.charge 8 + (H.charge 4 + _) ≤ _
    omega)).finish line (by omega)
    ⟨ypc, (y2.trans (congrArg (· + 64) x2)).trans (S.pop 64).symm, y27.trans x27⟩ y10

/-- The closure is a serializer for the driver of the double hash. -/
theorem closure_serializes {hashType : UInt32} (calls : ShaWrites p lib H e fee)
    (pool : Pool p lib H e) (deep : e + 520 ≤ depth)
    (code : ∀ t ∈ closureTexts, Linked p I start t)
    (tables : ∀ t ∈ closureTables, Constant p I start t)
    (cell : Span p.readable btcdRV64BinarySerializer 8 ∧ Span I btcdRV64BinarySerializer 8)
    (spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx) (lined : TxRead.Aligned start tx)
    (full : TxRead.Full start tx) (short : (Codec.encode (TxRead.body start tx)).length < 2 ^ 32)
    (closure : c.toNat % 8 = 0 ∧ Span p.readable c 20 ∧ Span I c 20)
    (captured : readLE start (c + 8) 8 = tx ∧
      (readLE start (c + 16) 4).truncate 32 = hashType.toBitVec) :
    HashDriver.Serializes p lib H depth (H.charge 8 + H.charge 4) I start
      btcdRV64CalcSignatureHashFuncBase c
      (Codec.encode (TxRead.body start tx) ++ Codec.encode hashType) := by
  intro s pc reg even frame table _ sink room
  subst reg
  let S : Spot := ⟨s.regs 2, depth, s.regs 27, s.regs 10, s.regs 11, 0, .digest, I, start⟩
  exact (closure_run (S := S) (msg := []) ⟨frame, table, sink⟩ pc even rfl rfl
    (.hash rfl (code _ (by simp [closureTexts, encodeTexts, texts])) calls) rfl pool deep code
    tables cell ⟨spans, lined, full, short⟩ rfl rfl closure captured room (by decide)).bind
    fun t done => .done ⟨done.back, done.took, done.effect⟩

end BtcLean.Impl.ISA.RV64.Wire
