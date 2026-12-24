import BtcLean.Impl.ISA.X86.ExecuteSigningResetCall
import BtcLean.Impl.ISA.X86.ExecuteSigningStartBuffer
import BtcLean.Impl.ISA.X86.GoType
import BtcLean.Impl.ISA.X86.HashDriverReset
import BtcLean.Impl.ISA.X86.HashDriverSeat

/-!
  # DoubleHashRaw up to its empty digest on x86-64

  The routine saves the frame pointer of its caller and its closure, clears
  its result, allocates a SHA-256 digest and resets it.

  Checked claims:
  * After the reset the digest holds the empty stream, for every caller and
    every closure.
-/

namespace BtcLean.Impl.ISA.X86.HashDriver

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (clearPair startHashMemory)

/-- The linked code that DoubleHashRaw runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64DoubleHashRawBase, btcdAMD64DoubleHashRaw),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject),
    (btcdAMD64ShaResetBase, btcdAMD64ShaReset),
    (btcdAMD64TypeAssertBase, btcdAMD64TypeAssert),
    (btcdAMD64ShaSumBase, btcdAMD64ShaSum),
    (btcdAMD64Sha256Base, btcdAMD64Sha256)]

/-- The code of the routine. -/
local notation "here" => btcdAMD64DoubleHashRawBase

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g : Word} {depth e : Nat}
  {I : Word → Prop} {start first : Memory} {s u : State} {post : State → Prop}
  {link base closure ptr ret : Word}

/-- The memory after the prologue. -/
private def saves (m : Memory) (sp base closure : Word) : Memory :=
  clearPair (clearPair (startHashMemory m (sp - 8) base closure) (sp - 8) 120) (sp - 8) 136

private theorem saves_eq (m : Memory) (sp base closure : Word) : saves m sp base closure =
    storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + word 96) base)
      (sp + word 144) closure) (sp + word 112) 0) (sp + word 120) 0) (sp + word 128) 0)
      (sp + word 136) 0 := by
  have at_ (a b : Word) (h : a = b + 8) : sp - 8 + a = sp + b := by bv_decide
  simp only [saves, clearPair, startHashMemory]
  rw [at_ 104 (word 96) (by decide), at_ 152 (word 144) (by decide),
    at_ (word 120) (word 112) (by decide), at_ (word (120 + 8)) (word 120) (by decide),
    at_ (word 136) (word 128) (by decide), at_ (word (136 + 8)) (word 136) (by decide)]

/-- The frame can be written, also at the word below it. -/
theorem lower {m : Memory}
    (f : GoFrame p H ⟨sp, depth, 152⟩ g I start m) (deep : 8 ≤ depth) :
    Span p.writable (sp - 8) 160 := f.held.low (k := 8) (n := 160) f.held.write deep
    (Nat.le_refl 160)

/-- The prologue writes only the frame and the result. -/
private theorem prologue (code : Linked p I start (here, btcdAMD64DoubleHashRaw))
    (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 152⟩ g I start s.mem)
    (run : Runs here (sp + 104) g s) (deep : 8 ≤ depth)
    (low : (sp + 104).toNat = sp.toNat + 104) :
    CheckedArrives p s fun t => Enters btcdAMD64NewObjectBase (here + 54) sp g
      (saves s.mem sp (s.regs 5) (s.regs 0)) t ∧ t.regs 0 = btcdAMD64ShaDigestTypeBase := by
  obtain ⟨pc', r, fl, m, fs⟩ := s
  obtain ⟨pc, stack, thread, lo, hi⟩ := run
  obtain rfl : pc' = _ := pc
  obtain rfl : r 14 = g := thread
  have write := user.write (lower f deep)
  have bound := f.bound
  have top : r 4 = sp - 8 + 112 := by
    rw [show r 4 = _ from stack]
    bv_decide
  obtain ⟨start', u, path, upc, usp, -, ug, -, u46, u47, umem⟩ := Execute.startHash (sp := sp - 8)
    (r := r) (f := fl) (fs := fs) (code.now f) code.1 write (user.read f.guard.2.1) (by
      change (readLE m (r 14 + 16) 8).toNat < _
      rw [show readLE m (r 14 + 16) 8 = _ from f.read f.guard.2.2,
        show sp - 8 + 112 = sp + 104 by bv_decide, low]
      dsimp only at bound
      omega) top
  obtain ⟨-, t, more, tpc, tsp, -, tg, -, t46, t47, t0, tmem⟩ :=
    Execute.startHashBuffer (sp := sp - 8) (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (mapped_after path (code.now f) code.1) code.1 write usp (u46.trans lo) (u47.trans hi)
  obtain ⟨upc', ur, uf, um, ufs⟩ := u
  obtain rfl : upc' = _ := upc
  refine ⟨start', t, path.trans more, ⟨⟨tpc, tsp, tg.trans ug, t46.trans (u46.trans lo),
    t47.trans (u47.trans hi)⟩, ?_⟩, t0⟩
  rw [tmem]
  change Execute.hashResultMemory um (sp - 8) = _
  rw [show um = _ from umem]
  rfl

/-- The memory after the prologue holds the frame pointer and the closure. -/
private theorem saved {m : Memory} (frame : GoFrame p H ⟨sp, depth, 152⟩ g I start m) :
    GoEffect p writerAssert H sp (area sp) 0 m (saves m sp base closure) ∧
      readLE (saves m sp base closure) (sp + word 104) 8 = readLE m (sp + word 104) 8 ∧
      readLE (saves m sp base closure) (sp + word 96) 8 = base ∧
      readLE (saves m sp base closure) (sp + word 144) 8 = closure := by
  have low (off : Nat) (fits : off + 8 ≤ 104) (m : Memory) (v : Word) :
      Changes (area sp) m (storeLE 8 m (sp + word off) v) := .store (.head _) fits rfl _ _
  have high (off : Nat) (fits : off + 8 ≤ 40) (m : Memory) (v : Word) :
      Changes (area sp) m (storeLE 8 m (sp + word (112 + off)) v) :=
    .store (off := off) (.tail _ (.head _)) fits (by
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl) _ _
  have writes : Changes (area sp) m (saves m sp base closure) := by
    rw [saves_eq]
    exact ((((((low 96 (by decide) _ _).trans (high 32 (by decide) _ _)).trans
      (high 0 (by decide) _ _)).trans (high 8 (by decide) _ _)).trans
      (high 16 (by decide) _ _)).trans (high 24 (by decide) _ _))
  refine ⟨.changes writes fun x mine r mem => ?_, ?_, ?_, ?_⟩
  · have off := frame.held.records x mine
    simp only [area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.held.off_base off (n := 104) (by dsimp only; omega)
    exact frame.held.off_high off (off := 112) (n := 40) (by dsimp only; omega)
  all_goals
    rw [saves_eq]
    simp (disch := decide) only [DisjointRead.read_field, word]
  all_goals exact Scan.read_eight _ _ _

/-- The method Reset runs from its entry to its return. -/
private theorem resets {m : Memory} (code : Linked p I start
    (btcdAMD64ShaResetBase, btcdAMD64ShaReset))
    (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 152⟩ g I start m) (deep : 8 ≤ depth)
    (at_ : Enters btcdAMD64ShaResetBase (here + 69) sp g m u) (arg : u.regs 0 = ptr)
    (own : GoOwned p H ⟨sp, depth, 152⟩ I ptr 120 m)
    (zero : ∀ i, i < 120 → u.mem (ptr + word i) = 0) :
    CheckedArrives p u fun t => Runs (here + 69) sp g t ∧ t.mem = resetMemory u.mem ptr := by
  subst arg
  obtain ⟨⟨upc, usp, ug, u46, u47⟩, um⟩ := at_
  have text : Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset u.mem := by
    rw [um]
    exact code.now (f.push deep)
  have read := user.read own.read
  have write := user.write own.write
  obtain ⟨pc, r, fl, m', fs⟩ := u
  obtain rfl : pc = _ := upc
  obtain ⟨start', ⟨pa, ra, fa, ma, sa⟩, one, apc, ar, -, am⟩ :=
    Execute.resetSHA256 (r := r) (f := fl) (fs := fs) text code.1 read (zero 112 (by decide))
  obtain rfl : pa = _ := apc
  obtain rfl : ra = _ := ar
  obtain rfl : ma = _ := am
  obtain ⟨-, ⟨pb, rb, fb, mb, sb⟩, two, bpc, b4, -, b14, -, b46, b47, b0, bm⟩ :=
    Execute.resetStore (r := ra) (f := fa) (fs := sa) text code.1 write
  obtain rfl : pb = _ := bpc
  have text2 := mapped_after two text code.1
  obtain ⟨-, ⟨pc, rc, fc, mc, sc⟩, three, cpc, cr, -, cm⟩ :=
    Execute.resetCounters (r := rb) (f := fb) (fs := sb) text2 code.1 (by
      rw [show rb 0 = _ from b0]
      exact write) (b46.trans u46) (b47.trans u47)
  obtain rfl : pc = _ := cpc
  obtain rfl : rc = _ := cr
  have done : mc = resetMemory ma (ra 0) := by
    rw [show mc = _ from cm, show mb = _ from bm, show rc 0 = _ from b0]
    rfl
  have top : rc 4 = sp - 8 := b4.trans usp
  have away : DisjointRead (ra 0) 120 (sp - 8) 8 := by
    have deepest := f.callee (k := 8) (d := 0) (top := 8) deep (by dsimp only; omega) rfl
    have inner := own.callee f (k := 8) (d := 0) (top := 8) deep (by dsimp only; omega)
    have gap := inner.frame deepest (off := 0) (l := 8) (Nat.le_refl 8)
    rw [show (StackArea.callee ⟨sp, depth, 152⟩ 8 0 8).sp + word 0 = sp - 8 from
      BitVec.add_zero _] at gap
    exact gap.flip
  have back : readLE mc (rc 4) 8 = here + 69 := by
    rw [top, done, (resetMemory_changes _ _).read (.single away), show ma = _ from um]
    exact Scan.read_eight _ _ _
  have four := (Execute.resetReturn (r := rc) (f := fc) (fs := sc) (mapped_after three text2 code.1)
    code.1 (by
      rw [top]
      exact user.read ((f.held.low (k := 8) (n := 8) f.held.read deep (by dsimp only; omega))))
    back).arrives
  obtain ⟨-, t, four, tpc, t4, -, t14, -, t46, t47, -, tm⟩ := four
  refine ⟨start', t, ((one.trans two).trans three).trans four, ⟨tpc, ?_, t14.trans (b14.trans ug),
    t46.trans (b46.trans u46), t47.trans (b47.trans u47)⟩, tm.trans done⟩
  rw [t4, show (_ : Word) = sp - 8 from top]
  bv_decide

/-- The empty digest at a new object, in the frame of the routine. -/
private theorem opened {m : Memory} {cost : Nat} (f : GoFrame p H ⟨sp, depth, 152⟩ g I start m)
    (deep : 8 ≤ depth) (effect : GoEffect p writerAssert H sp (area sp) cost first m)
    (back : readLE m (sp + word 104) 8 = link) (bp : readLE m (sp + word 96) 8 = base)
    (arg : readLE m (sp + word 144) 8 = closure) (own : GoOwned p H ⟨sp, depth, 152⟩ I ptr 120 m)
    (aligned : ptr.toNat % 8 = 0) (free : ∀ i, i < 120 → ¬H.live first (ptr + word i))
    (cached : writerAssert.Cached p H first) (zero : ∀ i, i < 120 → m (ptr + word i) = 0) :
    let heap := storeLE 8 (storeLE 8 m (sp + word 88) ptr) (sp - 8) ret
    (∀ i, i < 120 → heap (ptr + word i) = 0) ∧
      Seat p H sp g depth I start first link base closure ptr cost (resetMemory heap ptr) ∧
      ShaStream.At (resetMemory heap ptr) ptr [] := by
  intro heap
  have save : Changes [(sp + word 88, 8)] m (storeLE 8 m (sp + word 88) ptr) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have e1 : GoEffect p writerAssert H sp [(sp + word 88, 8)] 0 m _ :=
    f.own (l := 88) (n := 8) (by decide : 88 + 8 ≤ 152) ⟨_, .head _, .refl _⟩ save
  have f1 := f.after e1 fun x mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact f.spare (l := 88) (n := 8) (by decide : 88 + 8 ≤ 152) x mem
  have e2 : GoEffect p writerAssert H sp [(sp + word 88, 8)] 0 m heap :=
    e1.trans ((pushed (ret := ret) f1 deep).mono fun _ mem => by cases mem)
  have f2 := f1.push (ret := ret) deep
  have reset := resetMemory_changes heap ptr
  have own2 := own.after e2.grown
  have e3 : GoEffect p writerAssert H sp [(ptr, 120)] 0 heap (resetMemory heap ptr) :=
    own2.own (List.mem_singleton_self _) reset
  have clean : ∀ i, i < 120 → heap (ptr + word i) = 0 := fun i hi =>
    (e2.kept _ (own.safe.2 i hi) fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact own.frame f (off := 88) (l := 8) (by decide : 88 + 8 ≤ 152) i hi).trans (zero i hi)
  have keep (off : Nat) (fits : off + 8 ≤ 152) (gap : 88 + 8 ≤ off) :
      readLE (resetMemory heap ptr) (sp + word off) 8 = readLE m (sp + word off) 8 :=
    (reset.read (.single (own.frame f (off := off) fits).flip)).trans
      (e2.read (f.slot (off := off) fits) (.single (f.clear (l := 88) (n := 8) (off := off)
        (.inl gap) fits (by decide : 88 + 8 ≤ 152))))
  have total := effect.trans (e2.mono (qs := area sp) fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 88, rfl, (by decide : 88 + 8 ≤ 104)⟩)
  refine ⟨clean, {
    frame := f2.after e3 fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact own.apart x mem
    effect := total.fresh free reset
    back := (keep 104 (by decide) (by decide)).trans back
    bp := (keep 96 (by decide) (by decide)).trans bp
    arg := (keep 144 (by decide) (by decide)).trans arg
    obj := ?_
    owned := own2.after e3.grown
    aligned := aligned
    free := free
    cached := e3.cached (total.cached cached) }, .of_initial (resetInitial clean)⟩
  refine (reset.read (.single (own.frame f (off := 88) (l := 8)
    (by decide : 88 + 8 ≤ 152)).flip)).trans
    (((pushed (ret := ret) f1 deep).read (f1.slot (off := 88) (k := 8) (by decide : 88 + 8 ≤ 152))
      fun _ mem => by cases mem).trans (Scan.read_eight _ _ _))

/-- DoubleHashRaw runs from its entry to its empty digest. -/
theorem begin (code : ∀ t ∈ texts, Linked p I start t) (user : Canonical p)
    (type : Constant p I start (GoType.digest.base, GoType.digest.image))
    (f : GoFrame p H ⟨sp, depth, 152⟩ g I start s.mem) (run : Runs here (sp + 104) g s)
    (low : (sp + 104).toNat = sp.toNat + 104) (cached : writerAssert.Cached p H s.mem)
    (makes : GoType.Makes p lib H e) (deep : 8 + e ≤ depth) (room : H.charge 120 ≤ H.room s.mem)
    (next : ∀ t ptr, Runs (here + 69) sp g t →
      Seat p H sp g depth I start s.mem (readLE s.mem (sp + word 104) 8) (s.regs 5) (s.regs 0) ptr
        (H.charge 120) t.mem →
      ShaStream.At t.mem ptr [] → Served p lib post t) : Served p lib post s := by
  have driver := code _ (.head _)
  have some' : 8 ≤ depth := by omega
  refine .block (prologue driver user f run some' low) fun u ⟨at_, u0⟩ => ?_
  obtain ⟨effect, back, bp, arg⟩ := saved (base := s.regs 5) (closure := s.regs 0) f
  have frame := f.after effect (area_spare f)
  have object := code (btcdAMD64NewObjectBase, btcdAMD64NewObject) (by simp [texts])
  have hidden := pushed (ret := here + 54) frame some'
  rw [← at_.2] at hidden
  refine (makes .digest I start u (at_.enter frame object deep (by decide) (by decide)) u0
    (by rw [at_.2]; exact type.now (frame.push some')) type.1 (by
      have := (effect.trans (hidden.mono fun _ mem => by cases mem)).grown.room
      exact room.trans this)).run fun t ⟨back', align, read, write, free, live, zero, made⟩ => ?_
  have runs := at_.back back'
  have made' : GoEffect p writerAssert H sp [(sp, 8)] (H.charge 120) _ t.mem :=
    at_.effect frame some' made fun r one => by
      obtain rfl := List.mem_singleton.mp one
      refine .inr ⟨_, .head _, 0, ?_, Nat.le_refl 8⟩
      dsimp only
      rw [at_.1.stack, BitVec.sub_add_cancel]
      exact (BitVec.add_zero _).symm
  have wide := made'.mono (qs := area sp) fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, (by decide : 0 + 8 ≤ 104)⟩
  have frame' := frame.after wide (area_spare frame)
  have total := effect.trans wide
  rw [Nat.zero_add] at total
  have own : GoOwned p H ⟨sp, depth, 152⟩ I (t.regs 0) 120 t.mem :=
    .fresh (by rw [at_.2]; exact frame.push some') read write free live
  have keep (off : Nat) (fits : off + 8 ≤ 152) (gap : 8 ≤ off) :
      readLE t.mem (sp + word off) 8 = readLE (saves s.mem sp _ _) (sp + word off) 8 :=
    made'.read (frame.slot (off := off) fits) (.single (by
      simpa [word] using frame.clear (l := 0) (n := 8) (off := off) (.inl (by omega)) fits
        (by decide : 0 + 8 ≤ 152)))
  obtain ⟨clean, seat, stream⟩ := opened (ret := here + 69) frame' some' total
    ((keep 104 (by decide) (by decide)).trans back) ((keep 96 (by decide) (by decide)).trans bp)
    ((keep 144 (by decide) (by decide)).trans arg) own (align (by decide))
    (fun i hi old => free i hi ((effect.trans (hidden.mono fun _ mem => by cases mem)).grown.live _
      old)) cached zero
  have reset := code (btcdAMD64ShaResetBase, btcdAMD64ShaReset) (by simp [texts])
  have top : t.regs 4 = sp - 8 + 8 := by rw [BitVec.sub_add_cancel, runs.stack]
  refine .block (Execute.enterReset (sp := sp - 8) (r := t.regs) (f := t.flags) (fs := t.fsBase)
    (driver.now frame') driver.1 (user.write (lower f some')) top |> from_pc runs.pc)
    fun w ⟨wpc, wsp, _, wg, _, w46, w47, w0, wm⟩ => ?_
  have place : sp - 8 + 96 = sp + word 88 := by
    rw [word]
    bv_decide
  rw [Execute.resetStack, place] at wm
  have f1 := frame'.after (heap := storeLE 8 t.mem (sp + word 88) (t.regs 0)) (C := writerAssert)
    (rs := [(sp + word 88, 8)]) (cost := 0)
    (frame'.own (l := 88) (n := 8) (by decide : 88 + 8 ≤ 152) ⟨_, .head _, .refl _⟩
      (.store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _))
    fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact frame'.spare (l := 88) (n := 8) (by decide : 88 + 8 ≤ 152) x mem
  have entry : Enters btcdAMD64ShaResetBase (here + 69) sp g
      (storeLE 8 t.mem (sp + word 88) (t.regs 0)) w :=
    ⟨⟨wpc, wsp, wg.trans runs.thread, w46.trans runs.low, w47.trans runs.high⟩, wm⟩
  have own1 : GoOwned p H ⟨sp, depth, 152⟩ I (t.regs 0) 120
      (storeLE 8 t.mem (sp + word 88) (t.regs 0)) := own.after (cost := 0) (.plain fun x mine =>
    Changes.store (rs := [(sp + word 88, 8)]) (off := 0) (List.mem_singleton_self _) (by decide)
      (BitVec.add_zero _).symm _ _ x fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact frame'.held.off_high (frame'.held.records x mine) (off := 88) (n := 8)
          (by decide : 88 + 8 ≤ 152))
  refine .block (resets reset user f1 some' entry w0 own1 (by rwa [wm])) fun z ⟨zr, zm⟩ => ?_
  rw [wm] at zm
  exact next z _ zr (by rw [zm]; exact seat) (by rw [zm]; exact stream)

end BtcLean.Impl.ISA.X86.HashDriver
