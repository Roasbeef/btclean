import BtcLean.Impl.ISA.RV64.ExecuteWireTagAllocate
import BtcLean.Impl.ISA.RV64.ExecuteWireTagDone
import BtcLean.Impl.ISA.RV64.ExecuteWireTagFast
import BtcLean.Impl.ISA.RV64.ExecuteWireTagResult
import BtcLean.Impl.ISA.RV64.ExecuteWireTagSave
import BtcLean.Impl.ISA.RV64.ExecuteWireTagSend
import BtcLean.Impl.ISA.RV64.ExecuteWireTagSize
import BtcLean.Impl.ISA.RV64.WireFast
import BtcLean.Impl.ISA.RV64.WirePool
import BtcLean.Impl.ISA.RV64.WireSent

/-!
  # BinaryWrite of a UInt32 on RV64

  The callback of calcSignatureHash uses binary.Write for the hash type.

  Checked claims:
  * Every run with a UInt32 value appends its four bytes to the digest and
    returns a nil error. The four-byte slice comes from the allocator and the
    caller sees no trace of it.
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
  {e fee top : Nat} {s : State} {m : Memory} {sp b : Word} {r : Nat → Word}

/-- The code of BinaryWrite and of all functions that it calls. -/
def tagTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BinaryWriteBase, btcdRV64BinaryWrite),
    (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice), (btcdRV64ShaWriteBase, btcdRV64ShaWrite)] ++
  fastTexts

private theorem saved_stores : Changes (zone sp 208 48) m (tagSaved m sp r) := by
  unfold tagSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem size_stores (typ ptr : Word) :
    Changes (zone sp 208 48) m (sizeSaved m sp typ ptr) := by
  unfold sizeSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem count_stores : Changes (zone sp 208 48) m (storeLE 8 m (sp + 88) 4) :=
  spill _ _ (by decide) _ .refl

private theorem count_link : readLE (storeLE 8 m (sp + 88) 4) sp 8 = readLE m sp 8 := by
  have h : readLE (storeLE 8 m (sp + 88) 4) (sp + 0) 8 = readLE m (sp + 0) 8 := by
    simp (disch := decide) only [DisjointRead.read_field]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

private theorem count_above {off w : Nat} (high : 96 ≤ off) (fits : off + w ≤ 2 ^ 64) :
    readLE (storeLE 8 m (sp + 88) 4) (sp + word off) w = readLE m (sp + word off) w :=
  above (Scan.Framed.write (by decide) fun _ _ _ => rfl) high fits

private theorem pointer_stores (v : Word) : Changes (zone sp 208 48) m (storeLE 8 m (sp + 200) v) :=
  spill _ _ (by decide) _ .refl

private theorem pointer_fields (v : Word) :
    let out := storeLE 8 m (sp + 200) v
    readLE out sp 8 = readLE m sp 8 ∧ readLE out (sp + word 88) 8 = readLE m (sp + word 88) 8 ∧
      readLE out (sp + word 200) 8 = v ∧
      ∀ off w, 208 ≤ off → off + w ≤ 2 ^ 64 →
        readLE out (sp + word off) w = readLE m (sp + word off) w := by
  dsimp only
  refine ⟨?_, ?_, Scan.read_eight _ _ _, fun off w high fits =>
    above (Scan.Framed.write (by decide) fun _ _ _ => rfl) high fits⟩
  · have h : readLE (storeLE 8 m (sp + 200) v) (sp + 0) 8 = readLE m (sp + 0) 8 := by
      simp (disch := decide) only [DisjointRead.read_field]
    rwa [show sp + 0 = sp from BitVec.add_zero _] at h
  change readLE _ (sp + 88) 8 = readLE _ (sp + 88) 8
  simp (disch := decide) only [DisjointRead.read_field]

private theorem saved_link : readLE (tagSaved m sp r) sp 8 = r 1 := by
  have h : readLE (tagSaved m sp r) (sp + 0) 8 = r 1 := by
    dsimp only [tagSaved]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

private theorem size_link (typ ptr : Word) :
    readLE (sizeSaved m sp typ ptr) sp 8 = readLE m sp 8 := by
  have h : readLE (sizeSaved m sp typ ptr) (sp + 0) 8 = readLE m (sp + 0) 8 := by
    dsimp only [sizeSaved]
    simp (disch := decide) only [DisjointRead.read_field]
  rwa [show sp + 0 = sp from BitVec.add_zero _] at h

private theorem saved_fields :
    let out := tagSaved m sp r
    readLE out (sp + 216) 8 = r 10 ∧
      readLE out (sp + 224) 8 = r 11 ∧ readLE out (sp + 232) 8 = r 12 ∧
      readLE out (sp + 240) 8 = r 13 ∧ readLE out (sp + 248) 8 = r 14 ∧
      readLE out (sp + 256) 8 = r 15 := by
  dsimp only [tagSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

private theorem size_fields (typ ptr : Word) :
    let out := sizeSaved m sp typ ptr
    readLE out (sp + 216) 8 = readLE m (sp + 216) 8 ∧
      readLE out (sp + 224) 8 = readLE m (sp + 224) 8 ∧
      readLE out (sp + 232) 8 = readLE m (sp + 232) 8 ∧
      readLE out (sp + 240) 8 = readLE m (sp + 240) 8 ∧
      readLE out (sp + 248) 8 = readLE m (sp + 248) 8 ∧
      readLE out (sp + 256) 8 = readLE m (sp + 256) 8 := by
  dsimp only [sizeSaved]
  simp (disch := decide) only [DisjointRead.read_field, and_self]

/-- The spilled arguments of BinaryWrite. -/
private def Spills (S : Spot) (ptr : Word) (m : Memory) : Prop :=
  readLE m (S.sp + word 216) 8 = S.tab ∧ readLE m (S.sp + word 224) 8 = S.d ∧
    readLE m (S.sp + word 232) 8 = btcdRV64LittleEndianITabBase ∧
    readLE m (S.sp + word 240) 8 = btcdRV64ZeroBase ∧
    readLE m (S.sp + word 248) 8 = btcdRV64Uint32TypeBase ∧ readLE m (S.sp + word 256) 8 = ptr

private theorem Spills.same {ptr : Word} {heap : Memory} (h : Spills S ptr m)
    (same : ∀ off, 216 ≤ off → off + 8 ≤ 264 →
      readLE heap (S.sp + word off) 8 = readLE m (S.sp + word off) 8) : Spills S ptr heap := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨(same _ (by decide) (by decide)).trans h1, (same _ (by decide) (by decide)).trans h2,
    (same _ (by decide) (by decide)).trans h3, (same _ (by decide) (by decide)).trans h4,
    (same _ (by decide) (by decide)).trans h5, (same _ (by decide) (by decide)).trans h6⟩

/-- Every run from the entry spills the arguments and gets a slice of four
bytes that was free at the entry. -/
private theorem slice_run {post : State → Prop} {ptr : Word} (line : Line p H S top msg s.mem)
    (pc : s.pc = btcdRV64BinaryWriteBase) (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g)
    (pool : Pool p lib H e) (deep : e + 208 ≤ S.depth) (fits : 56 ≤ top)
    (code : ∀ t ∈ tagTexts, Linked p S.I S.start t)
    (tables : ∀ t ∈ tagTables, Constant p S.I S.start t) (table : s.regs 10 = S.tab)
    (digest : s.regs 11 = S.d) (order : s.regs 12 = btcdRV64LittleEndianITabBase)
    (object : s.regs 13 = btcdRV64ZeroBase) (type : s.regs 14 = btcdRV64Uint32TypeBase)
    (value : s.regs 15 = ptr) (room : H.charge 4 ≤ H.room s.mem)
    (next : ∀ t b, t.pc = btcdRV64BinaryWriteBase + 98 → t.regs 2 = (S.push 208).sp →
      t.regs 27 = S.g → t.regs 10 = b → Granted p H b 4 s.mem t.mem →
      Spills (S.push 208) ptr t.mem → readLE t.mem ((S.push 208).sp + word 88) 8 = 4 →
      Bench p H (S.push 208) 208 48 [] (s.regs 1) s.mem (H.charge 4) msg t.mem →
      Served p lib post t) : Served p lib post s := by
  have own := code (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite) (by simp [tagTexts])
  have size := code (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize) (by simp [tagTexts])
  have maker := code (btcdRV64MakeSliceBase, btcdRV64MakeSlice) (by simp [tagTexts])
  have byte := tables _ (.head _)
  have typ := tables (btcdRV64Uint32TypeBase, btcdRV64Uint32Type) (by simp [tagTables])
  have low : 80 < S.depth := by omega
  have o := line.opens (k := 208) (n := 48) stack thread own.1 (by omega) (by omega) rfl (by omega)
  have deep' : e ≤ (S.push 208).depth := by change e ≤ S.depth - 208; omega
  have first := wireTagSave (r := s.regs) (own.now line.frame) own.1 (o.safe 264 (by decide))
    (o.write 264 (by decide)) o.aligned o.top o.guard (line.lower (l := 80) stack thread low)
  refine Served.block (from_pc pc first) fun t ⟨tpc, t1, t2, t27, t10, t11, tm⟩ => ?_
  obtain ⟨f216, f224, f232, f240, f248, f256⟩ := saved_fields (m := s.mem)
    (sp := (S.push 208).sp) (r := s.regs)
  rw [← tm] at f216 f224 f232 f240 f248 f256
  have bench : Bench p H (S.push 208) 208 48 [] (s.regs 1) s.mem 0 msg t.mem :=
    .start o.line (fun _ none => absurd none List.not_mem_nil) (by rw [tm]; exact saved_stores)
      (by rw [tm]; exact saved_link)
  have args : Spills (S.push 208) ptr t.mem := ⟨f216.trans table, f224.trans digest,
    f232.trans order, f240.trans object, f248.trans type, f256.trans value⟩
  have ask := wireTagSize (r := t.regs) (sp := (S.push 208).sp) (size.now bench.frame) size.1
    (codeAway (o.write 24 (by decide)) size.1.2) (o.write 24 (by decide)) o.aligned t2
    (t10.trans type) ⟨by decide, typ.1.field 16 4 (by decide)⟩
    (fun i hi => bench.frame.spare (l := 8) (n := 16) (by decide : 8 + 16 ≤ 264) _
      ((typ.2.1.field 16 4 (by decide)).2 i hi)) (uint32_hash (typ.now bench.frame))
  refine Served.block (from_pc tpc ask) fun u ⟨upc, u1, u2, u27, um⟩ => ?_
  obtain ⟨g216, g224, g232, g240, g248, g256⟩ := size_fields (m := t.mem)
    (sp := (S.push 208).sp) (t.regs 10) (t.regs 11)
  rw [← um] at g216 g224 g232 g240 g248 g256
  have bench := bench.store (heap := u.mem) (by rw [um]; exact size_stores _ _)
    (by rw [um]; exact size_link _ _)
  obtain ⟨a216, a224, a232, a240, a248, a256⟩ := args
  have args : Spills (S.push 208) ptr u.mem := ⟨g216.trans a216, g224.trans a224,
    g232.trans a232, g240.trans a240, g248.trans a248, g256.trans a256⟩
  have give := wireTagResult (r := u.regs) (size.now bench.frame) size.1 (u1.trans t1)
  refine Served.block (from_pc upc give) fun v ⟨vpc, v2, v27, v10, v11, _, _, vm⟩ => ?_
  rw [← vm] at bench args
  have ask := wireTagAllocate (r := v.regs) (own.now bench.frame) own.1 (o.safe 208 (by decide))
    (o.write 208 (by decide)) o.aligned (v2.trans u2) v10 v11
  refine Served.block (from_pc vpc ask) fun w ⟨wpc, w1, w2, w27, w10, w11, w12, wm⟩ => ?_
  have bench := bench.store (heap := w.mem) (by rw [wm]; exact count_stores)
    (by rw [wm]; exact count_link)
  have args : Spills (S.push 208) ptr w.mem := args.same fun off high fits => by
    rw [wm]
    exact count_above (by omega) (by omega)
  have count : readLE w.mem ((S.push 208).sp + word 88) 8 = 4 := by
    rw [wm]
    exact Scan.read_eight _ _ _
  have answers := pool.make S.I S.start 4 w
    ⟨wpc, maker.now bench.frame, by rw [w1]; decide, by
      rw [w2, w27, v27, u27, t27, thread]
      exact bench.frame.enter deep' (by decide : 32 ≤ 264)⟩ w10 (byte.now bench.frame) byte.1
    w11 w12 (by decide) (by decide) (by have := bench.effect.grown.room; omega)
  refine answers.run fun x ⟨⟨xpc, x2, x27⟩, grant, effect⟩ => ?_
  rw [w2] at x2 effect
  have near : ∀ r ∈ [((S.push 208).sp + 8, 24)], (S.push 208).Local 208 r := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨8, rfl, by decide, by dsimp only; decide⟩
  have slot {off : Nat} (high : 32 ≤ off) (fits : off + 8 ≤ 264) :=
    bench.slot effect (off := off) (w := 8) fits fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .inr (.inr ⟨8, rfl, .inl high, by dsimp only; decide⟩)
  exact next x _ (xpc.trans w1) x2 (by rw [x27, w27, v27, u27, t27, thread]) rfl
    (grant.earlier bench.effect.grown) (args.same fun off high fits => slot (by omega) fits)
    ((slot (by decide) (by decide)).trans count)
    ((bench.quiet effect near).weaken (by omega))

/-- Every run from the call in the callback appends the four bytes of the value
to the digest. The value lies `l` bytes above the stack pointer. -/
theorem tag_run {v : UInt32} {l : Nat} (line : Line p H S top msg s.mem)
    (pc : s.pc = btcdRV64BinaryWriteBase)
    (link : s.regs 1 = btcdRV64CalcSignatureHashFuncBase + 104) (stack : s.regs 2 = S.sp)
    (thread : s.regs 27 = S.g) (calls : ShaWrites p lib H e fee) (pool : Pool p lib H e)
    (deep : e + 208 ≤ S.depth ∧ 400 < S.depth)
    (code : ∀ t ∈ tagTexts, Linked p S.I S.start t)
    (tables : ∀ t ∈ tagTables, Constant p S.I S.start t) (table : s.regs 10 = S.tab)
    (digest : s.regs 11 = S.d) (order : s.regs 12 = btcdRV64LittleEndianITabBase)
    (object : s.regs 13 = btcdRV64ZeroBase) (type : s.regs 14 = btcdRV64Uint32TypeBase)
    (ptr : s.regs 15 = S.sp + word l) (place : 56 ≤ l ∧ l % 4 = 0 ∧ l + 4 ≤ top)
    (value : (readLE s.mem (S.sp + word l) 4).truncate 32 = v.toBitVec)
    (room : H.charge 4 ≤ H.room s.mem) (short : msg.length < 2 ^ 60) :
    Served p lib (Sent p H S 48 (H.charge 4) (msg ++ Codec.encode v) s) s := by
  have own := code (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite) (by simp [tagTexts])
  have sha := code (btcdRV64ShaWriteBase, btcdRV64ShaWrite) (by simp [tagTexts])
  refine slice_run line pc stack thread pool deep.1 (by omega) code tables table digest order object
    type ptr room fun t b tpc t2 t27 t10 grant args count bench => ?_
  have low := line.push (k := 208) (n := 264) (by omega) rfl (by omega)
  have mine : GoOwned p H ((S.push 208).area 264) S.I b 4 t.mem :=
    .fresh low.frame grant.2.1 grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2
  have gap : DisjointRead b 4 S.d 120 := low.sink.miss grant.2.2.2.1
  have all := bench.effect
  have kept := (lift_zone (os := []) line.frame all (by omega)).read
    (b := S.sp + word l) (n := 4) (line.frame.slot place.2.2) fun r mem => by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (line.sink.frame line.frame place.2.2).flip
      exact line.frame.clear (l := 8) (n := 48) (.inl place.1) place.2.2
        (by change 8 + 48 ≤ top; omega)
  have bench : Bench p H (S.push 208) 208 48 [(b, 4)] (s.regs 1) t.mem 0 msg t.mem :=
    .start bench.toLine (fun o one => by obtain rfl := List.mem_singleton.mp one; exact mine)
      .refl bench.link
  obtain ⟨write, read, align⟩ := bench.area
  have call := wireTagFast (r := t.regs) (own.now bench.frame) own.1 (codeAway write own.1.2) read
    write align t2
  refine Served.block (from_pc tpc call) fun u
    ⟨upc, u1, u2, u27, u10, u11, _, u13, u14, u15, u16, um⟩ => ?_
  rw [t10] at u10 um
  obtain ⟨h0, h88, h200, high⟩ := pointer_fields (m := t.mem) (sp := (S.push 208).sp) b
  rw [← um] at h0 h88 h200 high
  have bench := bench.store (heap := u.mem) (by rw [um]; exact pointer_stores _) h0
  have ⟨_, _, a232, a240, a248, a256⟩ := args
  have args := args.same fun off low fits => high off 8 (by omega) (by omega)
  have ptr' : u.regs 16 = S.sp + word l := u16.trans a256
  have same : readLE u.mem (S.sp + word l) 4 = readLE s.mem (S.sp + word l) 4 := by
    rw [um]
    exact (Scan.Framed.write (size := 208) (by decide) (fun _ _ _ => rfl) _ _
      (line.far (by omega) (by omega) place.2.2)).trans kept
  have far : DisjointRead ((S.push 208).push 184).sp 248 (S.sp + word l) 4 := by
    have gap := line.far (k := 392) (j := 248) (off := l) (w := 4) (by omega) (by omega)
      place.2.2
    rwa [show (S.push 392).sp = ((S.push 208).push 184).sp from
      (BitVec.sub_sub S.sp 208 184).symm] at gap
  have load : DataAccess p.readable (S.sp + word l) 4 := by
    refine ⟨?_, line.frame.held.high line.frame.held.read place.2.2⟩
    have even := line.frame.aligned
    change S.sp.toNat % 8 = 0 at even
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine (fast_run (S := S.push 208) (v := v) bench.toLine upc u1 u2 (by rw [u27, t27]; rfl)
    (by change 192 < S.depth - 208; omega) (by decide)
    (fun q mem => code q (List.mem_append_right _ mem)) tables u10 (u11.trans count)
    (u13.trans a232) (u14.trans a240) (u15.trans a248) (by rw [ptr']; exact load)
    (by rw [ptr']; exact far) (by rw [ptr', same]; exact value) (bench.extra _ (.head _))
    gap).bind fun w ⟨wpc, w2, w27, bytes, stream, effect⟩ => ?_
  have slot {off : Nat} (high : 64 ≤ off) (fits : off + 8 ≤ 264) :=
    bench.slot effect (off := off) (w := 8) fits fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl (.head _))
      exact .inr (.inr ⟨8, rfl, .inl high, by dsimp only; decide⟩)
  have k88 := (slot (off := 88) (by decide) (by decide)).trans (h88.trans count)
  have k200 := (slot (off := 200) (by decide) (by decide)).trans h200
  obtain ⟨k216, k224, _⟩ := args.same fun off low fits => slot (by omega) fits
  have bench := bench.step effect (fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    rcases mem with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨8, rfl, le_rfl, by dsimp only; decide⟩)) stream
  have cell {off : Nat} (even : off % 8 = 0) (fits : off + 8 ≤ 264) :=
    bench.frame.load (off := off) fits even
  have method := bench.toLine.method
  change DataAccess p.readable (S.tab + 24) 8 ∧ readLE w.mem (S.tab + 24) 8 = _ at method
  have send := wireTagSend (r := w.regs) (sp := (S.push 208).sp) (own.now bench.frame) own.1 w2
    (cell (off := 88) (by decide) (by decide)) (cell (off := 200) (by decide) (by decide))
    (cell (off := 216) (by decide) (by decide))
    (by
      have at_ : readLE w.mem ((S.push 208).sp + 216) 8 = S.tab := k216
      rw [at_]
      exact method.1)
    (cell (off := 224) (by decide) (by decide))
    (by
      have at_ : readLE w.mem ((S.push 208).sp + 216) 8 = S.tab := k216
      rw [at_]
      exact method.2)
  refine Served.block (from_pc wpc send) fun x ⟨xpc, x1, x2, x27, x10, x11, x12, x13, xm⟩ => ?_
  have four : (Codec.encode v).length = 4 := encodeBitVecLE_length 4 _
  refine bench.write (input := Codec.encode v) (src := b) (cap := 4) calls
    (by change e ≤ S.depth - 208; omega) (by decide) sha xpc (by rw [x1]; decide) x2
    (x27.trans w27) (x10.trans k224) (x11.trans k200) (by rw [x12, four]; exact k88)
    (by rw [x13]; exact congrArg BitVec.toNat k88) four.le xm
    (by rw [four]; exact .owned (bench.extra _ (.head _))) (by rw [four]; exact gap.flip)
    (by rw [four]; exact bytes) (by omega) fun y ypc y2 y27 y11 _ _ bench => ?_
  have done := wireTagDone (r := y.regs) (own.now bench.frame) own.1
    (by rw [y2]; exact bench.access) (by rw [y2]; exact bench.link.trans link)
  refine Served.block (from_pc (ypc.trans x1) done) fun z ⟨zpc, z2, z27, z10, _, zm⟩ => .done ?_
  rw [← link] at zpc
  refine ⟨⟨zpc, ?_, z27.trans y27⟩, z10.trans y11, zm ▸ bench.sink.stream, ?_⟩
  · rw [z2, y2]
    exact (S.pop 208).symm
  rw [zm]
  exact lift_zone (os := []) line.frame (all.absorb grant.2.2.2.1 (bench.effect.mono fun r mem =>
    ⟨r, by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at mem ⊢
      tauto, .refl r⟩)) (by omega)

end BtcLean.Impl.ISA.RV64.Wire
