import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.X86.ExecuteWireDigestLast
import BtcLean.Impl.ISA.X86.ExecuteWireSecond
import BtcLean.Impl.ISA.X86.ExecuteWireSum
import BtcLean.Impl.ISA.X86.GoPush
import BtcLean.Impl.ISA.X86.HashDriverWriter

/-!
  # The complete run of DoubleHashRaw on x86-64

  DoubleHashRaw hashes whatever its closure writes. The closure gets the
  digest as an io.Writer. When it returns, the routine closes the digest,
  hashes the result once more and stores it for the caller.

  Checked claims:
  * For every closure that serializes a message, the caller receives the
    double SHA-256 hash of that message.
  * Nothing else changes outside the frame, the result and the runtime.
-/

namespace BtcLean.Impl.ISA.X86.HashDriver

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (copyFields copyFields_span copyFields_slot)

/-- The code of the routine. -/
local notation "here" => btcdAMD64DoubleHashRawBase

/-- The code at `f`, run with the closure `c`, appends `bytes` to the digest
that it receives as an io.Writer. -/
def Serializes (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (f c : Word) (bytes : List UInt8) : Prop :=
  ∀ s : State, Runs f (s.regs 4) (s.regs 14) s → s.regs 2 = c →
    (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47 →
    GoFrame p H ⟨s.regs 4, depth, 24⟩ (s.regs 14) I start s.mem →
    writerAssert.Table p H s.mem (s.regs 0) → writerAssert.Cached p H s.mem →
    GoSink p H ⟨s.regs 4, depth, 24⟩ I (s.regs 3) [] s.mem → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ ShaStream.At t.mem (s.regs 3) bytes ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 120), (s.regs 4 + 8, 16)] fee
        s.mem t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g : Word}
  {depth d e fee more cost : Nat} {I : Word → Prop} {start first : Memory} {s t : State}
  {post : State → Prop} {link base closure ptr f : Word} {bytes : List UInt8}

/-- Four copied words keep the bytes of the hash in their order. -/
theorem copied (m : Memory) (src dst : Word) :
    ShaReply.argument (copyFields m src dst 4) dst 32 = ShaReply.argument m src 32 := by
  have get (i : Nat) (fit : i < 4) := copyFields_slot m src dst 4 (by decide) i fit
  exact Core.Bip143.argument_words (by simpa [word] using get 0 (by decide)) (get 1 (by decide))
    (get 2 (by decide)) (get 3 (by decide))

/-- The two copies move the hash to the result, and the routine returns. -/
private theorem finish (code : ∀ t ∈ texts, Linked p I start t) (user : Canonical p)
    (h : Seat p H sp g depth I start first link base closure ptr cost t.mem)
    (run : Runs (here + 187) sp g t) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p t (fun u => Runs link (sp + 112) g u ∧ u.regs 5 = base ∧
      ShaReply.argument u.mem (sp + 112) 32 = ShaReply.argument t.mem sp 32 ∧
      GoEffect p writerAssert H sp (area sp) cost first u.mem) := by
  have driver := code _ (.head _)
  have text := driver.now h.frame
  have read (off : Nat) (fits : off + 32 ≤ 152) : UserSpan p.readable (sp + word off) 32 :=
    user.read (h.frame.held.high h.frame.held.read fits)
  have write (off : Nat) (fits : off + 32 ≤ 152) : UserSpan p.writable (sp + word off) 32 :=
    user.write (h.frame.held.high h.frame.held.write fits)
  have gap (off l : Nat) (gap : l + 32 ≤ off) (fits : l + 32 ≤ 152 ∧ off + 32 ≤ 152) :
      DisjointRead (sp + word off) 32 (sp + word l) 32 :=
    h.frame.clear (l := off) (n := 32) (off := l) (k := 32) (.inr gap) fits.1 fits.2
  have zero : sp + word 0 = sp := BitVec.add_zero _
  obtain ⟨here', ⟨pa, ra, fa, ma, sa⟩, one, apc, a4, -, a14, -, a46, a47, a6, a1, am⟩ :=
    from_pc run.pc (Execute.wireDriverFirst (r := t.regs) (f := t.flags) (fs := t.fsBase) text
      driver.1)
  obtain rfl : pa = _ := apc
  obtain rfl : ma = _ := am
  rw [run.stack] at a4 a6 a1
  have near := gap 56 0 (by decide) (by decide)
  rw [zero] at near
  obtain ⟨-, ⟨pb, rb, fb, mb, sb⟩, two, bpc, b4, -, b14, -, b46, b47, -, b1, bm⟩ :=
    Execute.wireDigestFirst (src := sp) (dst := sp + word 56) (r := ra) (f := fa) (fs := sa) text
      driver.1 near (by simpa [word] using read 0 (by decide)) (write 56 (by decide)) a6 a1
  obtain rfl : pb = _ := bpc
  have text2 := mapped_after two text driver.1
  obtain ⟨-, ⟨pc, rc, fc, mc, sc⟩, three, cpc, c4, -, c14, -, c46, c47, c1, c6, cm⟩ :=
    Execute.wireDriverLast (r := rb) (f := fb) (fs := sb) text2 driver.1
  obtain rfl : pc = _ := cpc
  obtain rfl : mc = _ := cm
  have b4' : rb 4 = sp := b4.trans a4
  obtain ⟨-, ⟨pd, rd, fd, md, sd⟩, four, dpc, d4, -, d14, -, d46, d47, -, -, dm⟩ :=
    Execute.wireDigestLast (src := sp + word 56) (dst := sp + word 112) (r := rc) (f := fc)
      (fs := sc) text2 driver.1 (gap 112 56 (by decide) (by decide)) (read 56 (by decide))
      (write 112 (by decide)) (c1.trans b1) (c6.trans (by rw [b4']; rfl))
  obtain rfl : pd = _ := dpc
  have move1 : Changes [(sp + word 56, 32)] t.mem mc := by
    rw [show mc = _ from bm]
    exact .framed (copyFields_span _ _ _ 4 4 (by decide) (by decide)) (List.mem_singleton_self _)
  have move2 : Changes [(sp + word 112, 32)] mc md := by
    rw [show md = _ from dm]
    exact .framed (copyFields_span _ _ _ 4 4 (by decide) (by decide)) (List.mem_singleton_self _)
  have e1 : GoEffect p writerAssert H sp (area sp) 0 t.mem mc :=
    h.frame.own (l := 56) (n := 32) (by decide : 56 + 32 ≤ 152)
      ⟨_, .head _, 56, rfl, (by decide : 56 + 32 ≤ 104)⟩ move1
  have frame := h.frame.after e1 (area_spare h.frame)
  have e2 : GoEffect p writerAssert H sp (area sp) 0 mc md :=
    frame.own (l := 112) (n := 32) (by decide : 112 + 32 ≤ 152)
      ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, (by decide : 0 + 32 ≤ 40)⟩ move2
  have keep (off : Nat) (low : 88 ≤ off ∧ off + 8 ≤ 112) :
      readLE md (sp + word off) 8 = readLE t.mem (sp + word off) 8 :=
    (move2.read (.single (h.frame.clear (l := 112) (n := 32) (off := off) (k := 8)
      (.inr low.2) (by dsimp only; omega) (by decide : 112 + 32 ≤ 152)))).trans
      (move1.read (.single (h.frame.clear (l := 56) (n := 32) (off := off) (k := 8)
        (.inl low.1) (by dsimp only; omega) (by decide : 56 + 32 ≤ 152))))
  have slot (off : Nat) (fits : off + 8 ≤ 152) : UserSpan p.readable (sp + word off) 8 :=
    user.read (h.frame.held.high h.frame.held.read fits)
  obtain ⟨-, x, five, xpc, x4, x5, x14, x46, x47, xm⟩ := leave (r := rd) (f := fd) (fs := sd)
    (t := link) (mapped_after four text2 driver.1) driver.1 (d4.trans (c4.trans b4'))
    (slot 96 (by decide)) (slot 104 (by decide)) ((keep 104 (by decide)).trans h.back) canonical
  refine ⟨here', x, (((one.trans two).trans three).trans four).trans five, ⟨xpc, x4,
    x14.trans (d14.trans (c14.trans (b14.trans (a14.trans run.thread)))),
    x46.trans (d46.trans (c46.trans (b46.trans (a46.trans run.low)))),
    x47.trans (d47.trans (c47.trans (b47.trans (a47.trans run.high))))⟩,
    x5.trans ((keep 96 (by decide)).trans h.bp), ?_, ?_⟩
  · rw [xm, show md = _ from dm]
    refine (copied _ _ _).trans ?_
    rw [show mc = _ from bm]
    exact copied _ _ _
  rw [xm]
  simpa using h.effect.trans (e1.trans e2)

/-- DoubleHashRaw returns the double hash of the serialized message. -/
theorem run (code : ∀ t ∈ texts, Linked p I start t) (user : Canonical p)
    (consts : ∀ t ∈ constants, Constant p I start t)
    (f' : GoFrame p H ⟨sp, depth, 152⟩ g I start s.mem) (runs : Runs here (sp + 104) g s)
    (low : (sp + 104).toNat = sp.toNat + 104)
    (canonical : (readLE s.mem (sp + word 104) 8).toNat < 2 ^ 47)
    (cached : writerAssert.Cached p H s.mem)
    (makes : GoType.Makes p lib H e) (calls : ShaCalls p lib H e fee) (deep : 8 + e ≤ depth)
    (within : 8 + d ≤ depth) (arg : Span p.readable (s.regs 0) 8 ∧ Span I (s.regs 0) 8)
    (entry : readLE start (s.regs 0) 8 = f) (canonical' : f.toNat < 2 ^ 47)
    (serial : Serializes p lib H d more I start f (s.regs 0) bytes)
    (short : bytes.length < 2 ^ 61) (room : H.charge 120 + fee + more + fee ≤ H.room s.mem) :
    Served p lib (fun u => Runs (readLE s.mem (sp + word 104) 8) (sp + 112) g u ∧
      u.regs 5 = s.regs 5 ∧ ShaReply.argument u.mem (sp + 112) 32 = Sha256.sha256d bytes ∧
      GoEffect p writerAssert H sp (area sp) (H.charge 120 + fee + more + fee) s.mem u.mem) s := by
  have some' : 8 ≤ depth := by omega
  refine begin code user (consts _ (.head _)) f' runs low cached makes deep (by omega)
    fun t ptr tr seat stream => ?_
  refine writer code user consts seat stream tr calls deep (by omega)
    fun u ur table seat stream => ?_
  have driver := code _ (.head _)
  have slot (off : Nat) (fits : off + 8 ≤ 152) : UserSpan p.readable (sp + word off) 8 :=
    user.read (f'.held.high f'.held.read fits)
  have below : UserSpan p.writable (sp - 8) 8 := by
    simpa using (user.write (lower f' some')).field 0 8 (by decide)
  refine Served.block (callClosure (r := u.regs) (f := u.flags) (fs := u.fsBase)
    (closure := s.regs 0) (code := f) (driver.now seat.frame) driver.1 ur.stack
    (slot 144 (by decide)) (slot 88 (by decide)) (user.read arg.1) below seat.arg
    ((seat.frame.read arg.2).trans entry) canonical' |> from_pc ur.pc)
    fun v ⟨vpc, v4, v14, v46, v47, v2, v0, v3, vm⟩ => ?_
  have at_ : Enters f (here + 165) sp g u.mem v :=
    ⟨⟨vpc, v4, v14.trans ur.thread, v46.trans ur.low, v47.trans ur.high⟩, vm⟩
  rw [show readLE u.mem (sp + 88) 8 = ptr from seat.obj] at v3
  have hidden := at_.hidden seat.frame some'
  have sink : GoSink p H ⟨sp, depth, 152⟩ I ptr [] u.mem := ⟨seat.owned, seat.aligned, stream⟩
  refine .bind (serial v ⟨vpc, rfl, rfl, at_.1.low, at_.1.high⟩ v2 (by rw [at_.link]; decide)
    (at_.callee seat.frame within (by decide)) (by rw [v0]; exact hidden.tables _ table)
    (hidden.cached seat.cached) (by rw [v3]; exact at_.sink seat.frame within (by decide) sink)
    (by
      have := seat.effect.grown.room
      have := hidden.grown.room
      omega)) fun w ⟨back, stream, effect⟩ => ?_
  have wr := at_.back back
  rw [v3] at stream
  have effect := at_.effect (qs := [(ptr, 120), (sp, 16)]) seat.frame some' effect fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inr ⟨_, .head _, by rw [v3]; exact .refl _⟩
    exact .inr ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩
  have seat := seat.after effect (by decide)
  have sum := code (btcdAMD64ShaSumBase, btcdAMD64ShaSum) (by simp [texts])
  refine Served.block (Execute.wireSum (r := w.regs) (f := w.flags) (fs := w.fsBase)
    (driver.now seat.frame) driver.1 (by rw [wr.stack]; exact slot 88 (by decide))
    (by rwa [wr.stack]) |> from_pc wr.pc)
    fun x ⟨xpc, x4, _, x14, _, x46, x47, x0, x3, x1, x7, xm⟩ => ?_
  rw [wr.stack] at x4 x0 xm
  rw [show readLE w.mem (sp + 88) 8 = ptr from seat.obj] at x0
  have at_ : Enters btcdAMD64ShaSumBase (here + 182) sp g w.mem x :=
    ⟨⟨xpc, x4, x14.trans wr.thread, x46.trans wr.low, x47.trans wr.high⟩, xm⟩
  have hidden := at_.hidden seat.frame some'
  have sink : GoSink p H ⟨sp, depth, 152⟩ I ptr bytes w.mem := ⟨seat.owned, seat.aligned, stream⟩
  refine (calls.sum I start bytes x (at_.enter seat.frame sum deep (by decide) (by decide))
    (by rw [x0]; exact at_.sink seat.frame deep (by decide) sink) short ⟨x3, x1, x7⟩ (by
      have := seat.effect.grown.room
      have := hidden.grown.room
      omega)).run fun y ⟨back, y3, y1, read, free, live, hash, effect⟩ => ?_
  have yr := at_.back back
  have held := at_.frame seat.frame some'
  have safe : Span (H.Safe sp y.mem) (y.regs 0) 32 := ⟨read.1, fun i hi =>
    GoHeap.fresh_safe held.used.whole (free i hi) (live i hi)⟩
  have off : Span (StackArea.mk sp depth 152).Off (y.regs 0) 32 := ⟨read.1, fun i hi =>
    held.used.free_off held.held (free i hi)⟩
  have effect := at_.effect (qs := [(ptr, 120), (sp, 32)]) seat.frame some' effect fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩
  have seat := seat.after effect (by decide)
  have one := code (btcdAMD64Sha256Base, btcdAMD64Sha256) (by simp [texts])
  refine Served.block (Execute.wireSecond (r := y.regs) (f := y.flags) (fs := y.fsBase)
    (driver.now seat.frame) driver.1 (by rwa [yr.stack]) |> from_pc yr.pc)
    fun z ⟨zpc, z4, _, z14, _, z46, z47, z0, z3, z1, zm⟩ => ?_
  rw [yr.stack] at z4 zm
  have at_ : Enters btcdAMD64Sha256Base (here + 187) sp g y.mem z :=
    ⟨⟨zpc, z4, z14.trans yr.thread, z46.trans yr.low, z47.trans yr.high⟩, zm⟩
  have size : (Sha256.sha256 bytes).length = 32 := Sha256.sha256_length bytes
  refine (calls.single I start (Sha256.sha256 bytes) z
    (at_.enter seat.frame one deep (by decide) (by decide)) (by rw [size]; decide)
    (by rw [z3, y3, size]; rfl) (by rw [z1, size]; exact y1)
    (by rw [z0, size]; exact at_.source seat.frame deep (by decide) ⟨read, safe, off⟩)
    (by rw [z0, z3, y3, at_.argument seat.frame some' safe]; exact hash)).run
    fun q ⟨back, final, effect⟩ => ?_
  have qr := at_.back back
  rw [at_.up] at final
  have effect := at_.effect (qs := [(ptr, 120), (sp, 56)]) seat.frame some' effect fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩
  have seat := seat.after effect (by decide)
  refine Served.block (finish code user seat qr canonical) fun u ⟨ur, u5, value, effect⟩ => ?_
  exact .done ⟨ur, u5, value.trans final, by simpa using effect⟩

end BtcLean.Impl.ISA.X86.HashDriver
