import BtcLean.Impl.ISA.RV64.ExecuteSigningHashAllocate
import BtcLean.Impl.ISA.RV64.ExecuteSigningHashFill
import BtcLean.Impl.ISA.RV64.ExecuteSigningResetInitial
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.HashDriverSeat

/-!
  # DoubleHashRaw up to its empty digest on RV64

  The routine saves its link and its closure, clears its result, allocates a
  SHA-256 digest and resets it.

  Checked claims:
  * After the reset the digest holds the empty stream, for every caller and
    every closure.
-/

namespace BtcLean.Impl.ISA.RV64.HashDriver

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked code that DoubleHashRaw runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64DoubleHashRawBase, btcdRV64DoubleHashRaw),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64ShaResetTrampolineBase, btcdRV64ShaResetTrampoline),
    (btcdRV64ShaResetBase, btcdRV64ShaReset),
    (btcdRV64TypeAssertTrampolineBase, btcdRV64TypeAssertTrampoline),
    (btcdRV64TypeAssertBase, btcdRV64TypeAssert),
    (btcdRV64ShaSumTrampolineBase, btcdRV64ShaSumTrampoline),
    (btcdRV64ShaSumBase, btcdRV64ShaSum),
    (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline),
    (btcdRV64Sha256Base, btcdRV64Sha256)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g : Word} {depth e : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {post : State → Prop} {link closure : Word}

/-- The prologue writes only the frame and the result. -/
private theorem prologue (code : Linked p I start
    (btcdRV64DoubleHashRawBase, btcdRV64DoubleHashRaw))
    (f : GoFrame p H ⟨sp, depth, 152⟩ g I start s.mem) (pc : s.pc = btcdRV64DoubleHashRawBase)
    (stack : s.regs 2 = sp + 104) (thread : s.regs 27 = g)
    (low : (sp + 104).toNat = sp.toNat + 104) :
    CheckedArrives p s (fun t => t.pc = btcdRV64DoubleHashRawBase + 78 ∧ t.regs 2 = sp ∧
      t.regs 27 = g ∧ t.mem =
        storeLE 32 (Execute.driverSaved s.mem sp (s.regs 1) (s.regs 10)) (sp + 112) 0) := by
  obtain ⟨pc', r, m⟩ := s
  obtain rfl : pc' = _ := pc
  obtain rfl : r 27 = g := thread
  have whole : Span p.writable sp 152 := f.held.base f.held.write
  have bound := f.bound
  obtain ⟨u, path, upc, usp, ug, x5, x6, umem⟩ := Execute.driverStart (r := r) (code.now f) code.1
    (f.text (k := 152) code.2.1 (by dsimp only; omega)) whole f.aligned stack
    ⟨f.guard.1, f.guard.2.1⟩ (by
      change (readLE m (r 27 + 16) 8).toNat < (r 2).toNat
      rw [show readLE m (r 27 + 16) 8 = _ from f.read f.guard.2.2, show r 2 = _ from stack, low]
      dsimp only at bound
      omega)
  have mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw u.mem :=
    path.mapped (code.now f) code.1.2
  obtain ⟨t, more, tpc, tsp, tg, tmem⟩ := Execute.driverFill (r := u.regs) (sp := sp + 112) mapped
    code.1 ((f.text (k := 152) code.2.1 (by dsimp only; omega)).storeField 112 32 (by decide))
    (whole.field 112 32 (by decide)) (f.store (off := 112) (by dsimp only; omega) (by decide)).1
    x5 (by rw [x6, BitVec.add_assoc]; rfl)
  obtain ⟨upc', ur, um⟩ := u
  obtain rfl : upc' = _ := upc
  refine ⟨t, path.trans more, tpc, tsp.trans usp, tg.trans ug, ?_⟩
  rw [tmem]
  exact congrArg (storeLE 32 · (sp + 112) 0) umem

/-- The memory after the prologue holds the link and the closure. -/
private theorem saved {m : Memory} {link closure : Word}
    (frame : GoFrame p H ⟨sp, depth, 152⟩ g I start m) :
    let heap := storeLE 32 (Execute.driverSaved m sp link closure) (sp + 112) 0
    GoEffect p writerAssert H sp (area sp) 0 m heap ∧ readLE heap sp 8 = link ∧
      readLE heap (sp + word 144) 8 = closure := by
  intro heap
  have writes : Changes (area sp) m heap := by
    have one : Changes (area sp) m (storeLE 8 m sp link) :=
      .store (base := sp) (size := 104) (off := 0) (.head _) (by decide)
        (BitVec.add_zero _).symm _ _
    have two := one.trans (Changes.store (base := sp + 112) (size := 40) (off := 32) (width := 8)
      (a := sp + 144) (.tail _ (.head _)) (by decide) (by rw [BitVec.add_assoc]; rfl) _ closure)
    exact two.trans (Changes.store (base := sp + 112) (size := 40) (off := 0) (width := 32)
      (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm _ 0)
  have clear {l n off k : Nat} (gap : l + n ≤ off ∨ off + k ≤ l) (fits : off + k ≤ 152)
      (inner : l + n ≤ 152) := frame.clear (l := l) (n := n) (off := off) (k := k) gap fits inner
  refine ⟨.changes writes fun x mine r mem => ?_, ?_, ?_⟩
  · have off := frame.held.records x mine
    simp only [area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame.held.off_base off (n := 104) (by dsimp only; omega)
    exact frame.held.off_high off (off := 112) (n := 40) (by dsimp only; omega)
  · have a := clear (l := 112) (n := 32) (off := 0) (k := 8) (by omega) (by omega) (by omega)
    have b := clear (l := 144) (n := 8) (off := 0) (k := 8) (by omega) (by omega) (by omega)
    simp only [word, BitVec.add_zero] at a b
    exact ((a.read_store _ 0).trans (b.read_store _ closure)).trans (Scan.read_eight _ _ _)
  have a := clear (l := 112) (n := 32) (off := 144) (k := 8) (by omega) (by omega) (by omega)
  exact (a.read_store _ 0).trans (Scan.read_eight _ _ _)

/-- The initial digest at a new object, in the frame of the routine. -/
theorem opened {m : Memory} {ptr : Word} {cost : Nat}
    (frame : GoFrame p H ⟨sp, depth, 152⟩ g I start m)
    (effect : GoEffect p writerAssert H sp (area sp) cost first m) (back : readLE m sp 8 = link)
    (arg : readLE m (sp + word 144) 8 = closure) (own : GoOwned p H ⟨sp, depth, 152⟩ I ptr 120 m)
    (aligned : ptr.toNat % 8 = 0) (free : ∀ i, i < 120 → ¬H.live first (ptr + word i))
    (cached : writerAssert.Cached p H first) (zero : ∀ i, i < 120 → m (ptr + word i) = 0) :
    let heap := Execute.resetMemory (storeLE 8 m (sp + 96) ptr) ptr
    Seat p H sp g depth I start first link closure ptr cost heap ∧ ShaStream.At heap ptr [] := by
  intro heap
  have save : Changes [(sp + 96, 8)] m (storeLE 8 m (sp + 96) ptr) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have e1 : GoEffect p writerAssert H sp (area sp) 0 m (storeLE 8 m (sp + 96) ptr) :=
    frame.own (l := 96) (n := 8) (by decide : 96 + 8 ≤ 152)
      ⟨_, .head _, 96, rfl, (by decide : 96 + 8 ≤ 104)⟩ save
  have f1 := frame.after e1 fun x mem r inside => by
    simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · simpa [word] using frame.spare (l := 0) (n := 104) (by dsimp only; omega) x mem
    exact frame.spare (l := 112) (n := 40) (by dsimp only; omega) x mem
  have reset : Changes [(ptr, 120)] (storeLE 8 m (sp + 96) ptr) heap :=
    .framed (Execute.resetMemory_frame _ _) (List.mem_singleton_self _)
  have own1 := own.after e1.grown
  have e2 := (effect.trans e1).fresh free reset
  have local2 : GoEffect p writerAssert H sp [(ptr, 120)] 0 _ heap :=
    own1.own (List.mem_singleton_self _) reset
  have f2 := f1.after local2 fun x mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact own.apart x mem
  have keep (off : Nat) (fits : off + 8 ≤ 152) (gap : 96 + 8 ≤ off ∨ off + 8 ≤ 96) :
      readLE heap (sp + word off) 8 = readLE m (sp + word off) 8 :=
    (reset.read (.single (own.frame frame (off := off) fits).flip)).trans
      (save.read (.single (frame.clear (l := 96) (n := 8) (off := off) gap fits
      (by decide : 96 + 8 ≤ 152))))
  have at0 := keep 0 (by decide) (by decide)
  rw [show sp + word 0 = sp from BitVec.add_zero _] at at0
  have clean : ∀ j : Nat, j < 120 → storeLE 8 m (sp + 96) ptr (ptr + word j) = 0 := fun j hj =>
    (save.byte (.single (own.frame frame (off := 96) (l := 8) (by decide : 96 + 8 ≤ 152))) hj).trans
    (zero j hj)
  exact ⟨{
    frame := f2
    effect := e2
    back := at0.trans back
    arg := (keep 144 (by decide) (by decide)).trans arg
    obj := (reset.read (.single (own.frame frame (off := 96) (l := 8)
    (by decide : 96 + 8 ≤ 152)).flip)).trans
      (Scan.read_eight _ _ _)
    owned := own1.after local2.grown
    aligned := aligned
    free := free
    cached := e2.cached cached }, .of_initial (Execute.resetInitial clean)⟩

/-- DoubleHashRaw runs from its entry to its empty digest. -/
theorem begin (code : ∀ t ∈ texts, Linked p I start t)
    (type : Constant p I start (GoType.digest.base, GoType.digest.image))
    (f : GoFrame p H ⟨sp, depth, 152⟩ g I start s.mem) (pc : s.pc = btcdRV64DoubleHashRawBase)
    (stack : s.regs 2 = sp + 104) (thread : s.regs 27 = g)
    (low : (sp + 104).toNat = sp.toNat + 104) (cached : writerAssert.Cached p H s.mem)
    (makes : GoType.Makes p lib H e) (deep : e ≤ depth) (room : H.charge 120 ≤ H.room s.mem)
    (next : ∀ t ptr, t.pc = btcdRV64DoubleHashRawBase + 100 → t.regs 2 = sp → t.regs 27 = g →
      Seat p H sp g depth I start s.mem (s.regs 1) (s.regs 10) ptr (H.charge 120) t.mem →
      ShaStream.At t.mem ptr [] → Served p lib post t) : Served p lib post s := by
  have driver := code _ (.head _)
  refine .block (prologue driver f pc stack thread low) fun u ⟨upc, usp, ug, um⟩ => ?_
  obtain ⟨effect, back, arg⟩ := saved (link := s.regs 1) (closure := s.regs 10) f
  rw [← um] at effect back arg
  have frame := f.after effect fun x mem r inside => by
    simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · simpa [word] using f.spare (l := 0) (n := 104) (by dsimp only; omega) x mem
    exact f.spare (l := 112) (n := 40) (by dsimp only; omega) x mem
  have tramp := code (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
    (by simp [texts])
  have object := code (btcdRV64NewObjectBase, btcdRV64NewObject) (by simp [texts])
  refine .block (Execute.driverAllocate (r := u.regs) (driver.now frame) driver.1
    (tramp.now frame) tramp.1 |> from_pc upc) fun v ⟨vpc, link, vsp, vg, arg0, vm⟩ => ?_
  rw [usp] at vsp
  rw [ug] at vg
  have enter : GoEnter p H e 16 btcdRV64NewObjectBase btcdRV64NewObject I start v := {
    pc := vpc
    loaded := by rw [vm]; exact object.now frame
    even := by rw [link]; decide
    frame := by rw [vsp, vg, vm]; exact frame.enter deep (by decide : 16 ≤ 152) }
  refine (makes .digest I start v enter arg0 (by rw [vm]; exact type.now frame) type.1 (by
    have := effect.grown.room
    rw [vm]
    exact room.trans this)).run fun t ⟨⟨tpc, tsp, tg⟩, align, read, write, free, live, zero,
      made⟩ => ?_
  rw [vm] at free made
  rw [vsp] at made tsp
  rw [vg] at tg
  rw [link] at tpc
  have made' : GoEffect p writerAssert H sp (area sp) (H.charge 120) u.mem t.mem :=
    made.mono fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .head _, 8, rfl, (by decide : 8 + 8 ≤ 104)⟩
  have spare : ∀ x, I x → Outside [(sp + 8, 8)] x := fun x mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact frame.spare (l := 8) (n := 8) (by decide : 8 + 8 ≤ 152) x mem
  have frame' := frame.after made spare
  have total := effect.trans made'
  rw [Nat.zero_add] at total
  have own : GoOwned p H ⟨sp, depth, 152⟩ I (t.regs 10) 120 t.mem :=
    .fresh frame read write free live
  have keep (off : Nat) (fits : off + 8 ≤ 152) (gap : 8 + 8 ≤ off ∨ off + 8 ≤ 8) :
      readLE t.mem (sp + word off) 8 = readLE u.mem (sp + word off) 8 :=
    made.read (frame.slot (off := off) fits)
      (.single (frame.clear (l := 8) (n := 8) (off := off) gap fits (by decide : 8 + 8 ≤ 152)))
  have at0 := keep 0 (by decide) (by decide)
  rw [show sp + word 0 = sp from BitVec.add_zero _] at at0
  have aligned := align (by decide)
  obtain ⟨seat, stream⟩ := opened frame' total (at0.trans back)
    ((keep 144 (by decide) (by decide)).trans arg) own aligned
    (fun i hi old => free i hi (effect.grown.live _ old)) cached zero
  have reset := code (btcdRV64ShaResetBase, btcdRV64ShaReset) (by simp [texts])
  have jump := code (btcdRV64ShaResetTrampolineBase, btcdRV64ShaResetTrampoline) (by simp [texts])
  refine .block (Execute.enterReset (r := t.regs) (driver.now frame') driver.1 (jump.now frame')
    jump.1 (frame'.apart (off := 96) driver.2.1 (by decide : 96 + 8 ≤ 152))
    (frame'.apart (off := 96) jump.2.1 (by decide : 96 + 8 ≤ 152))
    (frame'.store (off := 96) (by decide : 96 + 8 ≤ 152) (by decide)) tsp |> from_pc tpc)
    fun w ⟨wpc, wl, wsp, wg, w0, wm⟩ => ?_
  have gap : DisjointRead (t.regs 10) 120 btcdRV64ShaResetBase btcdRV64ShaReset.size :=
    codeAway write reset.1.2
  have text : Mapped btcdRV64ShaResetBase btcdRV64ShaReset w.mem := by
    rw [wm]
    exact (reset.now frame').afterStore 8 _
      (frame'.apart (off := 96) reset.2.1 (by decide : 96 + 8 ≤ 152))
  have variant : readLE w.mem (w.regs 10 + 112) 1 = 0 := by
    rw [w0, wm]
    have miss : DisjointRead (sp + 96) 8 (t.regs 10 + 112) 1 :=
      (own.frame frame' (off := 96) (l := 8) (by decide : 96 + 8 ≤ 152)).field 112 1 (by decide)
    rw [miss.read_store]
    have byte := zero 112 (by decide)
    simp only [word] at byte
    simp [readLE, byte]
  refine .block (Execute.reset256 (r := w.regs) text reset.1
    ⟨Nat.mod_one _, by rw [w0]; exact read.field 112 1 (by decide)⟩ variant |> from_pc wpc)
    fun x ⟨xpc, xl, xsp, xg, x0, xm⟩ => ?_
  refine .block (Execute.resetStore (r := x.regs) (sp := t.regs 10) (by rwa [xm]) reset.1 gap write
    aligned (x0.trans w0) |> from_pc xpc) fun y ⟨ypc, yl, ysp, yg, y0, ym⟩ => ?_
  have text' : Mapped btcdRV64ShaResetBase btcdRV64ShaReset y.mem := by
    rw [ym, xm]
    exact (Changes.framed (Execute.resetWords_frame _ _) (List.mem_singleton_self _)).mapped
      (.single fun i hi => Nat.le_trans (by decide) (gap i hi)) text
  obtain ⟨before, z, path, -, last, zpc, zsp, zg, z0, zm⟩ :=
    Execute.resetReturn (r := y.regs) (m := y.mem) text' reset.1 (by rwa [y0]) (by rwa [y0])
      (by rwa [y0]) (yl.trans (xl.trans (wl)))
  refine .block (from_pc ypc ⟨z, path.tail last, rfl⟩) fun _ same => ?_
  subst same
  have done : z.mem = Execute.resetMemory (storeLE 8 t.mem (sp + 96) (t.regs 10)) (t.regs 10) := by
    rw [zm, ym, xm, wm, y0]
    rfl
  rw [← done] at seat stream
  exact next z _ zpc (zsp.trans (ysp.trans (xsp.trans wsp)))
    (zg.trans (yg.trans (xg.trans (wg.trans tg)))) seat stream

end BtcLean.Impl.ISA.RV64.HashDriver
