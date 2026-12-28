import BtcLean.Impl.ISA.RV64.ExecuteWireDigestCopy
import BtcLean.Impl.ISA.RV64.ExecuteWireDigestStart
import BtcLean.Impl.ISA.RV64.ExecuteWireSecond
import BtcLean.Impl.ISA.RV64.ExecuteWireSum
import BtcLean.Impl.ISA.RV64.HashDriverWriter

/-!
  # DoubleHashRaw on RV64

  The Go signature hashes pass a closure to chainhash.DoubleHashRaw. The
  closure serializes one message into the writer that it receives. The routine
  hashes the message twice and leaves the result above its own frame.

  Checked claims:
  * For every closure that serializes `bytes`, the result is the double
    SHA-256 hash of `bytes`.
  * The caller keeps its frame, its inputs and all earlier objects.
-/

namespace BtcLean.Impl.ISA.RV64.HashDriver

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code at `f`, run with the closure `c`, appends `bytes` to the digest
that it receives as an io.Writer. -/
def Serializes (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (f c : Word) (bytes : List UInt8) : Prop :=
  ∀ s : State, s.pc = f → s.regs 26 = c → s.regs 1 &&& ~~~1 = s.regs 1 →
    GoFrame p H ⟨s.regs 2, depth, 24⟩ (s.regs 27) I start s.mem →
    writerAssert.Table p H s.mem (s.regs 10) → writerAssert.Cached p H s.mem →
    GoSink p H ⟨s.regs 2, depth, 24⟩ I (s.regs 11) [] s.mem → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ ShaStream.At t.mem (s.regs 11) bytes ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 120), (s.regs 2 + 8, 16)] fee
        s.mem t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g : Word} {depth e fee more cost : Nat}
  {I : Word → Prop} {start first : Memory} {s t : State} {post : State → Prop}
  {link closure ptr f : Word} {bytes : List UInt8}

/-- A complete copy keeps the bytes of the hash in their order. -/
theorem copied {m heap : Memory} {src dst : Word}
    (copy : Core.Copy.Prefix m heap src dst 32 32) :
    ShaReply.argument heap dst 32 = ShaReply.argument m src 32 := by
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (copy.2 j.val j.isLt)

/-- The two copies move the hash to the result, and the routine returns. -/
private theorem finish (code : ∀ t ∈ texts, Linked p I start t)
    (h : Seat p H sp g depth I start first link closure ptr cost t.mem)
    (pc : t.pc = btcdRV64DoubleHashRawBase + 192) (stack : t.regs 2 = sp) (thread : t.regs 27 = g)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p t (fun u => u.pc = link ∧ u.regs 2 = sp + 104 ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + 112) 32 = ShaReply.argument t.mem (sp + 8) 32 ∧
      GoEffect p writerAssert H sp (area sp) cost first u.mem) := by
  have driver := code _ (.head _)
  have text := driver.now h.frame
  have read (off : Nat) (fits : off + 32 ≤ 152) : Span p.readable (sp + word off) 32 :=
    h.frame.held.high h.frame.held.read fits
  have write (off : Nat) (fits : off + 32 ≤ 152) : Span p.writable (sp + word off) 32 :=
    h.frame.held.high h.frame.held.write fits
  obtain ⟨u, one, upc, usp, ug, u8, u7, u6, um⟩ :=
    from_pc pc (Execute.driverFirst (r := t.regs) text driver.1)
  rw [stack] at usp u8 u7 u6
  rw [← um] at text
  obtain ⟨v, two, vpc, vsp, vg, copy⟩ := Execute.driverCopy (s := u) (src := sp + 8)
    (dst := sp + 64)
    text driver.1 (codeAway (write 64 (by decide)) driver.1.2) 202 (.inl rfl) (read 8 (by decide))
    (write 64 (by decide)) (h.frame.clear (l := 64) (n := 32) (off := 8) (k := 32) (by decide)
      (by decide : 8 + 32 ≤ 152) (by decide : 64 + 32 ≤ 152)) upc u6 u8 u7
  have move1 : Changes [(sp + 64, 32)] u.mem v.mem := .framed copy.1 (List.mem_singleton_self _)
  have text2 := two.mapped text driver.1.2
  obtain ⟨w, three, wpc, wsp, wg, w8, w7, w6, wm⟩ :=
    from_pc vpc (Execute.driverLast (r := v.regs) text2 driver.1)
  rw [vsp, usp] at wsp w8 w7 w6
  rw [← wm] at text2
  obtain ⟨x, four, xpc, xsp, xg, copy2⟩ := Execute.driverCopy (s := w) (src := sp + 64)
    (dst := sp + 112) text2 driver.1 (codeAway (write 112 (by decide)) driver.1.2) 284 (.inr rfl)
    (read 64 (by decide)) (write 112 (by decide)) (h.frame.clear (l := 112) (n := 32) (off := 64)
      (k := 32) (by decide) (by decide : 64 + 32 ≤ 152) (by decide : 112 + 32 ≤ 152)) wpc w6 w8 w7
  have move2 : Changes [(sp + 112, 32)] w.mem x.mem := .framed copy2.1 (List.mem_singleton_self _)
  have same : ShaReply.argument v.mem (sp + 64) 32 = ShaReply.argument t.mem (sp + 8) 32 := by
    rw [← um]
    exact copied copy
  have local1 : GoEffect p writerAssert H sp (area sp) 0 t.mem v.mem :=
    h.frame.own (l := 64) (n := 32) (by decide : 64 + 32 ≤ 152)
      ⟨_, .head _, 64, rfl, (by decide : 64 + 32 ≤ 104)⟩ (um ▸ move1)
  have frame := h.frame.after local1 fun x mem r inside => by
    simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · simpa [word] using h.frame.spare (l := 0) (n := 104) (by dsimp only; omega) x mem
    exact h.frame.spare (l := 112) (n := 40) (by dsimp only; omega) x mem
  have local2 : GoEffect p writerAssert H sp (area sp) 0 v.mem x.mem :=
    frame.own (l := 112) (n := 32) (by decide : 112 + 32 ≤ 152)
      ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, (by decide : 0 + 32 ≤ 40)⟩ (wm ▸ move2)
  have base : DisjointRead (sp + 64) 32 sp 8 ∧ DisjointRead (sp + 112) 32 sp 8 := by
    have a := h.frame.clear (l := 64) (n := 32) (off := 0) (k := 8) (by decide)
      (by decide : 0 + 8 ≤ 152) (by decide : 64 + 32 ≤ 152)
    have b := h.frame.clear (l := 112) (n := 32) (off := 0) (k := 8) (by decide)
      (by decide : 0 + 8 ≤ 152) (by decide : 112 + 32 ≤ 152)
    simp only [word, BitVec.add_zero] at a b
    exact ⟨a, b⟩
  have back : readLE x.mem sp 8 = link := by
    rw [move2.read (.single base.2), wm, move1.read (.single base.1), um]
    exact h.back
  have ret : DataAccess p.readable sp 8 := by
    have a := h.frame.load (off := 0) (by decide : 0 + 8 ≤ 152) (by decide)
    simpa only [word, BitVec.add_zero] using a
  have spx : x.regs 2 = sp := xsp.trans wsp
  obtain ⟨y, five, ypc, ysp, yg, ym⟩ := from_pc xpc (leave (r := x.regs) (t := link)
    (four.mapped text2 driver.1.2) driver.1 (by rwa [spx]) (by rwa [spx]) even)
  refine ⟨y, one.trans (two.trans (three.trans (four.trans five))), ypc, ysp.trans (by rw [spx]),
    yg.trans (xg.trans (wg.trans (vg.trans (ug.trans thread)))), ?_, ?_⟩
  · rw [ym]
    refine (copied copy2).trans ?_
    rw [wm]
    exact same
  rw [ym]
  simpa using h.effect.trans (local1.trans local2)

/-- DoubleHashRaw returns the double hash of the serialized message. -/
theorem run (code : ∀ t ∈ texts, Linked p I start t)
    (consts : ∀ t ∈ constants, Constant p I start t)
    (f' : GoFrame p H ⟨sp, depth, 152⟩ g I start s.mem) (pc : s.pc = btcdRV64DoubleHashRawBase)
    (stack : s.regs 2 = sp + 104) (thread : s.regs 27 = g)
    (low : (sp + 104).toNat = sp.toNat + 104) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (cached : writerAssert.Cached p H s.mem)
    (makes : GoType.Makes p lib H e) (calls : ShaCalls p lib H e fee) (deep : e ≤ depth)
    (arg : (s.regs 10).toNat % 8 = 0 ∧ Span p.readable (s.regs 10) 8 ∧ Span I (s.regs 10) 8)
    (entry : readLE start (s.regs 10) 8 = f) (evenF : f &&& ~~~1 = f)
    (serial : Serializes p lib H depth more I start f (s.regs 10) bytes)
    (short : bytes.length < 2 ^ 61) (room : H.charge 120 + fee + more + fee ≤ H.room s.mem) :
    Served p lib (fun u => u.pc = s.regs 1 ∧ u.regs 2 = s.regs 2 ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + 112) 32 = Sha256.sha256d bytes ∧
      GoEffect p writerAssert H sp (area sp) (H.charge 120 + fee + more + fee) s.mem u.mem) s := by
  refine begin code (consts _ (.head _)) f' pc stack thread low cached makes deep (by omega)
    fun t ptr tpc tsp tg seat stream => ?_
  refine writer code consts seat stream tpc tsp tg calls deep (by omega)
    fun u upc usp ug table seat stream => ?_
  have driver := code _ (.head _)
  have same : readLE u.mem (s.regs 10) 8 = f := (seat.frame.read arg.2.2).trans entry
  refine Served.block (callClosure (r := u.regs) (closure := s.regs 10) (f := f)
    (driver.now seat.frame)
    driver.1
    (by rw [usp]; exact seat.frame.load (off := 144) (by decide : 144 + 8 ≤ 152) (by decide))
    (by rw [usp]; exact seat.frame.load (off := 96) (by decide : 96 + 8 ≤ 152) (by decide))
    ⟨arg.1, arg.2.1⟩ (by rw [usp]; exact seat.arg) same evenF |> from_pc upc)
    fun v ⟨vpc, vl, v26, v10, v11, vsp, vg, vm⟩ => ?_
  rw [usp] at vsp v11
  rw [ug] at vg
  rw [show readLE u.mem (sp + 96) 8 = ptr from seat.obj] at v11
  rw [← vm] at seat stream table
  have sink : GoSink p H ⟨sp, depth, 152⟩ I ptr [] v.mem := ⟨seat.owned, seat.aligned, stream⟩
  refine .bind (serial v vpc v26 (by rw [vl]; decide)
    (by rw [vsp, vg]; exact seat.frame.enter le_rfl (by decide : 24 ≤ 152)) (by rwa [v10])
    seat.cached
    (by rw [vsp, v11]; exact sink.enter seat.frame le_rfl (by decide : 24 ≤ 152))
    (by have := seat.effect.grown.room; omega)) fun w ⟨⟨wpc, wsp, wg⟩, stream, effect⟩ => ?_
  rw [vl] at wpc
  rw [vsp] at wsp
  rw [vg] at wg
  rw [vsp, v11] at effect
  rw [v11] at stream
  have seat := seat.after effect (by decide)
  have sum := code (btcdRV64ShaSumBase, btcdRV64ShaSum) (by simp [texts])
  have sumJump := code (btcdRV64ShaSumTrampolineBase, btcdRV64ShaSumTrampoline) (by simp [texts])
  refine Served.block (Execute.wireSum (r := w.regs) (driver.now seat.frame) driver.1
    (sumJump.now seat.frame) sumJump.1
    (by rw [wsp]; exact seat.frame.load (off := 96) (by decide : 96 + 8 ≤ 152) (by decide))
    |> from_pc wpc) fun x ⟨xpc, xl, xsp, xg, x10, x11, x12, x13, xm⟩ => ?_
  rw [wsp] at xsp x10
  rw [wg] at xg
  rw [show readLE w.mem (sp + 96) 8 = ptr from seat.obj] at x10
  rw [← xm] at seat stream
  have sink : GoSink p H ⟨sp, depth, 152⟩ I ptr bytes x.mem := ⟨seat.owned, seat.aligned, stream⟩
  refine (calls.sum I start bytes x ⟨xpc, sum.now seat.frame, by rw [xl]; decide,
    by rw [xsp, xg]; exact seat.frame.enter deep (by decide : 40 ≤ 152)⟩
    (by rw [xsp, x10]; exact sink.enter seat.frame deep (by decide : 40 ≤ 152)) short
    ⟨x11, x12, x13⟩
    (by have := seat.effect.grown.room; omega)).run
    fun y ⟨⟨ypc, ysp, yg⟩, y11, y12, read, free, live, hash, effect⟩ => ?_
  rw [xl] at ypc
  rw [xsp] at ysp effect
  rw [xg] at yg
  have safe : Span (H.Safe sp y.mem) (y.regs 10) 32 := ⟨read.1, fun i hi =>
    GoHeap.fresh_safe seat.frame.used.whole (free i hi) (live i hi)⟩
  have off : Span (StackArea.mk sp depth 152).Off (y.regs 10) 32 := ⟨read.1, fun i hi =>
    seat.frame.used.free_off seat.frame.held (free i hi)⟩
  have seat := seat.after (effect.mono fun r mem => ⟨r, .tail _ mem, .refl r⟩) (by decide)
  have one := code (btcdRV64Sha256Base, btcdRV64Sha256) (by simp [texts])
  have oneJump := code (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline) (by simp [texts])
  refine Served.block (Execute.wireSecond (r := y.regs) (driver.now seat.frame) driver.1
    (oneJump.now seat.frame) oneJump.1 |> from_pc ypc)
    fun z ⟨zpc, zl, zsp, zg, z10, z11, z12, zm⟩ => ?_
  rw [ysp] at zsp
  rw [yg] at zg
  rw [← zm] at seat hash safe
  have source : Source p H ⟨sp, depth, 152⟩ z.mem (z.regs 10) 32 := by
    rw [z10]
    exact ⟨read, safe, off⟩
  have size : (Sha256.sha256 bytes).length = 32 := Sha256.sha256_length bytes
  refine (calls.single I start (Sha256.sha256 bytes) z ⟨zpc, one.now seat.frame, by rw [zl]; decide,
    by rw [zsp, zg]; exact seat.frame.enter deep (by decide : 64 ≤ 152)⟩ (by rw [size]; decide)
    (by rw [z11, y11, size]; rfl) (by rw [z12, size]; exact y12.1) (by rw [z12]; exact y12.2)
    (by rw [zsp, size]; exact source.enter seat.frame deep (by decide : 64 ≤ 152))
    (by rw [z10, z11, y11]; exact hash)).run fun q ⟨⟨qpc, qsp, qg⟩, final, effect⟩ => ?_
  rw [zl] at qpc
  rw [zsp] at qsp effect final
  rw [zg] at qg
  have seat := seat.after (effect.mono fun r mem => ⟨r, .tail _ mem, .refl r⟩) (by decide)
  refine Served.block (finish code seat qpc qsp qg even) fun u ⟨upc, usp, ug, value, effect⟩ => ?_
  exact .done ⟨upc, usp.trans stack.symm, ug, value.trans final, by simpa using effect⟩

end BtcLean.Impl.ISA.RV64.HashDriver
