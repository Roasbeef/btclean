import BtcLean.Impl.ISA.RV64.ExecuteSerializerReceive
import BtcLean.Impl.ISA.RV64.ExecuteSerializerStart
import BtcLean.Impl.ISA.RV64.WireBench
import BtcLean.Impl.ISA.RV64.WireBuffer
import BtcLean.Impl.ISA.RV64.WireGate
import BtcLean.Impl.ISA.RV64.WirePool

/-!
  # How btcd's RV64 serializer gets its buffer

  BtcEncode saves its arguments and tries to receive a buffer from the pool.
  If the pool is empty, it allocates eight bytes.

  Checked claims:
  * Every run from the entry reaches the start of the serialization with a
    buffer that was not in use at the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {e : Nat} {s : State} {tx sp b : Word} {m heap : Memory} {post : State → Prop}

/-- The code of BtcEncode up to its body. -/
def borrowTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64TxEncodeBase, btcdRV64TxEncode),
    (btcdRV64SelectRecvTrampolineBase, btcdRV64SelectRecvTrampoline),
    (btcdRV64SelectRecvBase, btcdRV64SelectRecv),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice)]

/-- The arguments that BtcEncode keeps in its caller's spill slots. -/
def Kept (S : Spot) (tx : Word) (m : Memory) : Prop :=
  readLE m (S.sp + 168) 8 = tx ∧ readLE m (S.sp + 176) 8 = S.tab ∧
    readLE m (S.sp + 184) 8 = S.d ∧ readLE m (S.sp + 192) 4 = 0 ∧ readLE m (S.sp + 196) 4 = 1

/-- The arguments stay in place with the spill slots. -/
theorem Kept.same (h : Kept S tx m) (same : ∀ off w, 168 ≤ off → off + w ≤ 200 →
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w) : Kept S tx heap :=
  ⟨(same 168 8 (by decide) (by decide)).trans h.1,
    (same 176 8 (by decide) (by decide)).trans h.2.1,
    (same 184 8 (by decide) (by decide)).trans h.2.2.1,
    (same 192 4 (by decide) (by decide)).trans h.2.2.2.1,
    (same 196 4 (by decide) (by decide)).trans h.2.2.2.2⟩

private theorem start_stores (r : Nat → Word) :
    Changes (zone sp 160 32) m (serializerSaved m sp r) := by
  unfold serializerSaved
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ <|
    spill _ _ (by decide) _ .refl

private theorem start_fields (r : Nat → Word) :
    let out := serializerSaved m sp r
    readLE out (sp + 0) 8 = r 1 ∧ readLE out (sp + 168) 8 = r 10 ∧
      readLE out (sp + 176) 8 = r 11 ∧ readLE out (sp + 184) 8 = r 12 ∧
      readLE out (sp + 192) 4 = r 13 &&& 0xffffffff ∧
      readLE out (sp + 196) 4 = r 14 &&& 0xffffffff := by
  dsimp only [serializerSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, slot_four, and_self]

private theorem element_stores : Changes (zone sp 160 32) m (emptyElement m sp) := by
  unfold emptyElement
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

private theorem slice_stores : Changes (zone sp 160 32) m (serializerSlice m sp b) := by
  unfold serializerSlice
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

/-- Three stores at the element spare the link and the arguments. -/
private theorem spare (writes : Scan.Framed m heap (sp + 128) 24) {off w : Nat}
    (gap : off + w ≤ 128 ∨ 152 ≤ off) (fits : off + w ≤ 2 ^ 32) :
    readLE heap (sp + word off) w = readLE m (sp + word off) w := by
  refine writes _ _ (DisjointRead.atOffsets _ fun j => ?_)
  have hj := j.isLt
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

/-- Every run from the entry reaches the start of the serialization with a
buffer that was free at the entry. -/
theorem borrow_run (line : Line p H S 40 msg s.mem) (pc : s.pc = btcdRV64TxEncodeBase)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g) (pool : Pool p lib H e)
    (deep : e + 160 ≤ S.depth) (code : ∀ t ∈ borrowTexts, Linked p S.I S.start t)
    (byte : Constant p S.I S.start (btcdRV64ByteTypeBase, btcdRV64ByteType))
    (cell : Span p.readable btcdRV64BinarySerializer 8 ∧ Span S.I btcdRV64BinarySerializer 8)
    (body : s.regs 10 = tx) (table : s.regs 11 = S.tab) (digest : s.regs 12 = S.d)
    (protocol : s.regs 13 = 0) (mode : s.regs 14 = 1) (room : H.charge 8 ≤ H.room s.mem)
    (next : ∀ t b, t.pc = btcdRV64TxEncodeBase + 142 → t.regs 2 = (S.push 160).sp →
      t.regs 27 = S.g → t.regs 5 = b → t.regs 6 = 8 → t.regs 16 = 8 →
      Granted p H b 8 s.mem t.mem → Kept (S.push 160) tx t.mem →
      Bench p H (S.push 160) 160 32 [] (s.regs 1) s.mem (H.charge 8) msg t.mem →
      Served p lib post t) : Served p lib post s := by
  have own := code _ (.head _)
  have o := line.opens (k := 160) (n := 32) stack thread own.1 (by omega) (by omega) rfl le_rfl
  have loaded {m : Memory} {c : Nat}
      (h : Bench p H (S.push 160) 160 32 [] (s.regs 1) s.mem c msg m) := own.now h.frame
  have deep' : e ≤ (S.push 160).depth := by change e ≤ S.depth - 160; omega
  have slot : DataAccess p.readable btcdRV64BinarySerializer 8 := ⟨by decide, cell.1⟩
  have first := serializerStart (r := s.regs) (own.now line.frame) own.1 (o.safe 200 (by decide))
    (o.write 200 (by decide)) o.aligned o.top o.guard
    (line.lower (l := 32) stack thread (by omega))
  refine Served.block (from_pc pc first) fun t ⟨tpc, t2, t27, tm⟩ => ?_
  obtain ⟨f0, f168, f176, f184, f192, f196⟩ := start_fields (m := s.mem) (sp := (S.push 160).sp)
    s.regs
  rw [← tm] at f0 f168 f176 f184 f192 f196
  have bench : Bench p H (S.push 160) 160 32 [] (s.regs 1) s.mem 0 msg t.mem :=
    .start o.line (fun _ none => absurd none List.not_mem_nil) (by rw [tm]; exact start_stores _)
      (by rwa [show (S.push 160).sp + 0 = (S.push 160).sp from BitVec.add_zero _] at f0)
  have args : Kept (S.push 160) tx t.mem := ⟨f168.trans body, f176.trans table, f184.trans digest,
    f192.trans (by rw [protocol]; rfl), f196.trans (by rw [mode]; rfl)⟩
  have link {m heap : Memory} (writes : Scan.Framed m heap ((S.push 160).sp + 128) 24) :
      readLE heap (S.push 160).sp 8 = readLE m (S.push 160).sp 8 := by
    have eq := spare (off := 0) (w := 8) writes (.inl (by decide)) (by decide)
    rwa [show (S.push 160).sp + word 0 = (S.push 160).sp from BitVec.add_zero _] at eq
  have jump := code (btcdRV64SelectRecvTrampolineBase, btcdRV64SelectRecvTrampoline)
    (by simp [borrowTexts])
  have target := code (btcdRV64SelectRecvBase, btcdRV64SelectRecv) (by simp [borrowTexts])
  have ask := serializerReceive (r := t.regs) (loaded bench) own.1 (o.safe 200 (by decide))
    (o.write 200 (by decide)) o.aligned (jump.now bench.frame) jump.1
    (codeAway (o.write 200 (by decide)) jump.1.2) t2 slot
  refine Served.block (from_pc tpc ask) fun u ⟨upc, u1, u2, u27, u10, u11, um⟩ => ?_
  have framed : Scan.Framed t.mem u.mem ((S.push 160).sp + 128) 24 := by
    rw [um]
    exact emptyElement_frame
  have prior := bench
  have bench := bench.store (heap := u.mem) (by rw [um]; exact element_stores) (link framed)
  have args := args.same fun off w high fits => spare framed (.inr (by omega)) (by omega)
  have link' : readLE t.mem btcdRV64BinarySerializer 8 =
      readLE u.mem btcdRV64BinarySerializer 8 :=
    (prior.frame.read cell.2).trans (bench.frame.read cell.2).symm
  have elem := bench.part (d := e) (up := 24) (off := 128) (l := 24) deep' (by decide) (by decide)
  have answers := pool.recv S.I S.start u
    ⟨upc, target.now bench.frame, by rw [u1]; decide, by
      rw [u2, u27, t27, thread]
      exact bench.frame.enter deep' (by decide : 24 ≤ 200)⟩
    (u11.trans (link' ▸ rfl))
    (by
      rw [u10, BitVec.toNat_add]
      have even := o.aligned
      change (_ + 128) % 2 ^ 64 % 8 = 0
      omega)
    (by rw [u2, u10]; exact elem)
  refine answers.run fun v ⟨⟨vpc, v2, v27⟩, result, effect⟩ => ?_
  rw [u2] at v2 effect
  rw [u10] at result effect
  have kept {rs : List (Word × Nat)} {c : Nat} {m heap : Memory}
      (b : Bench p H (S.push 160) 160 32 [] (s.regs 1) s.mem c msg m) {more : Nat}
      (e : GoEffect p writerAssert H (S.push 160).sp rs more m heap)
      (inside : ∀ r ∈ rs, (S.push 160).Local 160 r) (args : Kept (S.push 160) tx m) :
      Kept (S.push 160) tx heap := args.same fun off w high fits =>
    b.slot e fits fun r mem =>
      have ⟨l, base, _, le⟩ := inside r mem
      .inr (.inr ⟨l, base, .inl (by omega), by omega⟩)
  have near : ∀ r ∈ [((S.push 160).sp + 128, 24), ((S.push 160).sp + 8, 16)],
      (S.push 160).Local 160 r := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨128, rfl, by decide, by dsimp only; decide⟩
    exact ⟨8, rfl, by decide, by dsimp only; decide⟩
  have args := kept bench effect near args
  have before := bench.effect.grown
  have bench := bench.quiet effect near
  rcases result with miss | ⟨hit, grant, cap⟩
  · have alloc := code (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
      (by simp [borrowTexts])
    have maker := code (btcdRV64MakeSliceBase, btcdRV64MakeSlice) (by simp [borrowTexts])
    have call := serializerMiss (r := v.regs) (loaded bench) own.1 miss (alloc.now bench.frame)
      alloc.1
    refine Served.block (from_pc (vpc.trans u1) call) fun w
      ⟨wpc, w1, w2, w27, w10, w11, w12, wm⟩ => ?_
    rw [← wm] at bench args
    have answers := pool.make S.I S.start 8 w
      ⟨wpc, maker.now bench.frame, by rw [w1]; decide, by
        rw [w2, v2, w27, v27, u27, t27, thread]
        exact bench.frame.enter deep' (by decide : 32 ≤ 200)⟩ w10 (byte.now bench.frame) byte.1
      w11 w12 (by decide) le_rfl (by have := bench.effect.grown.room; omega)
    refine answers.run fun x ⟨⟨xpc, x2, x27⟩, grant, effect⟩ => ?_
    rw [w2, v2] at x2 effect
    have near : ∀ r ∈ [((S.push 160).sp + 8, 24)], (S.push 160).Local 160 r := fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨8, rfl, by decide, by dsimp only; decide⟩
    have args := kept bench effect near args
    have grant := grant.earlier bench.effect.grown
    have bench := bench.quiet effect near
    have put := serializerInstall (r := x.regs) (loaded bench) own.1 (o.safe 160 (by decide))
      (o.write 160 (by decide)) o.aligned x2
    refine Served.block (from_pc (xpc.trans w1) put) fun y ⟨ypc, y2, y27, y5, y6, y16, ym⟩ => ?_
    have framed : Scan.Framed x.mem y.mem ((S.push 160).sp + 128) 24 := by
      rw [ym]
      exact serializerSlice_frame
    have last := bench.store (heap := y.mem) (by rw [ym]; exact slice_stores) (link framed)
    have ⟨_, step⟩ := bench.toLine.stores (heap := y.mem) (by rw [ym]; exact slice_stores)
    refine next y (x.regs 10) ypc y2 (by rw [y27, x27, w27, v27, u27, t27, thread]) y5 y6 y16
      (grant.later step.grown)
      (args.same fun off w high fits => spare framed (.inr (by omega)) (by omega))
      (last.weaken (by omega))
  have put := serializerHit (r := v.regs) (b := readLE v.mem ((S.push 160).sp + 128) 8)
    (loaded bench) own.1 (o.safe 160 (by decide)) (o.write 160 (by decide))
    (o.read 160 (by decide)) o.aligned v2 hit rfl (by rw [BitVec.add_assoc] at cap; exact cap)
  refine Served.block (from_pc (vpc.trans u1) put) fun y ⟨ypc, y2, y27, y5, y6, y16, ym⟩ => ?_
  have framed : Scan.Framed v.mem y.mem ((S.push 160).sp + 128) 24 := by
    rw [ym]
    exact serializerSlice_frame
  have last := bench.store (heap := y.mem) (by rw [ym]; exact slice_stores) (link framed)
  have ⟨_, step⟩ := bench.toLine.stores (heap := y.mem) (by rw [ym]; exact slice_stores)
  exact next y _ ypc y2 (by rw [y27, v27, u27, t27, thread]) y5 y6 y16
    ((grant.earlier before).later step.grown)
    (args.same fun off w high fits => spare framed (.inr (by omega)) (by omega))
    (last.weaken (Nat.zero_le _))

end BtcLean.Impl.ISA.RV64.Wire
