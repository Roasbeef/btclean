import BtcLean.Impl.ISA.RV64.HashDriverBlocks
import BtcLean.Impl.ISA.RV64.ExecuteSigningAssert
import BtcLean.Impl.ISA.RV64.ExecuteSigningCache
import BtcLean.Impl.ISA.RV64.HashDriverStart
import BtcLean.Impl.ISA.RV64.ShaCalls

/-!
  # The writer of DoubleHashRaw on RV64

  The routine turns its digest into an io.Writer. It looks for the method
  table in the cache of the assertion, and it calls the runtime after a miss.

  Checked claims:
  * For every valid cache the routine continues with a method table of the
    digest and with the same frame and digest.
-/

namespace BtcLean.Impl.ISA.RV64.HashDriver

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The constants of DoubleHashRaw. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(GoType.digest.base, GoType.digest.image), (btcdRV64HashITabBase, btcdRV64HashITab)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g : Word} {depth e fee cost : Nat}
  {I : Word → Prop} {start first : Memory} {t : State} {post : State → Prop}
  {link closure ptr : Word}

/-- The method table of the linked digest holds the hash of its type. -/
private theorem typeHash {m : Memory} (tab : Mapped btcdRV64HashITabBase btcdRV64HashITab m) :
    readLE m (btcdRV64HashITabBase + 16) 4 = writerAssert.hash :=
  (Text.readText (by decide) tab 16 4 (by decide)).trans (by decide +kernel)

/-- The routine finds or makes the method table. -/
theorem writer (code : ∀ t ∈ texts, Linked p I start t)
    (consts : ∀ t ∈ constants, Constant p I start t)
    (h : Seat p H sp g depth I start first link closure ptr cost t.mem)
    (stream : ShaStream.At t.mem ptr []) (pc : t.pc = btcdRV64DoubleHashRawBase + 100)
    (stack : t.regs 2 = sp) (thread : t.regs 27 = g) (calls : ShaCalls p lib H e fee)
    (deep : e ≤ depth) (room : cost + fee ≤ H.room first)
    (next : ∀ u, u.pc = btcdRV64DoubleHashRawBase + 164 → u.regs 2 = sp → u.regs 27 = g →
      writerAssert.Table p H u.mem (u.regs 10) →
      Seat p H sp g depth I start first link closure ptr (cost + fee) u.mem →
      ShaStream.At u.mem ptr [] → Served p lib post u) : Served p lib post t := by
  have driver := code _ (.head _)
  have text := driver.now h.frame
  refine .block (Execute.driverAssertion (r := t.regs) text driver.1 |> from_pc pc)
    fun u ⟨upc, desc, usp, ug, um⟩ => ?_
  rw [← um] at h stream text
  have cell := (h.cached _ (.head _)).1
  obtain ⟨-, step, eq⟩ := Execute.driverAcquire (r := u.regs) text driver.1 desc
    ⟨cell.1, cell.2.1⟩
  rw [eq] at step
  refine .block (from_pc upc ⟨_, .single step, rfl⟩) fun v hv => ?_
  subst hv
  have hash := consts (btcdRV64HashITabBase, btcdRV64HashITab) (.tail _ (.head _))
  have cache := (h.cached _ (.head _)).2.1
  refine .block (loadMask (r := put u.regs 5 (readLE u.mem btcdRV64WriterAssertBase 8)) text
    driver.1 ⟨by decide, hash.1.field 16 4 (by decide)⟩ ⟨cache.1, cache.2.1⟩)
    fun w ⟨wpc, w6, w7, w5, w10, wsp, wg, wm⟩ => ?_
  rw [typeHash (hash.now h.frame)] at w6
  rw [← wm] at h stream text
  obtain ⟨n, probes⟩ := (h.cached _ (.head _)).2.2
  refine .block (probe (H := H) text driver.1 n w.regs (by
    rw [w5, w7, w6, wm]
    rw [wm] at probes
    exact probes) |> from_pc wpc) fun x ⟨xsp, xg, xm, route⟩ => ?_
  have spx : x.regs 2 = sp := xsp.trans (wsp.trans (usp.trans stack))
  have gx : x.regs 27 = g := xg.trans (wg.trans (ug.trans thread))
  rw [← xm] at h stream text
  rcases route with ⟨xpc, table⟩ | ⟨xpc, x9, x10, x11⟩
  · refine next x xpc spx gx (xm ▸ table) ?_ stream
    exact { h with effect := h.effect.weaken (Nat.le_add_right _ _) }
  have jump := code (btcdRV64TypeAssertTrampolineBase, btcdRV64TypeAssertTrampoline)
    (by simp [texts])
  have object := code (btcdRV64TypeAssertBase, btcdRV64TypeAssert) (by simp [texts])
  refine .block (Execute.driverAssert (r := x.regs) text driver.1 (jump.now h.frame) jump.1 x9
    |> from_pc xpc) fun y ⟨ypc, yl, y10, y11, ysp, yg, ym⟩ => ?_
  rw [← ym] at h stream text
  have enter : GoEnter p H e 24 btcdRV64TypeAssertBase btcdRV64TypeAssert I start y := {
    pc := ypc
    loaded := object.now h.frame
    even := by rw [yl]; decide
    frame := by rw [ysp, yg, spx, gx]; exact h.frame.enter deep (by decide : 24 ≤ 152) }
  refine (calls.assertion I start y enter (by
      rw [y10, x10, w10]
      exact List.mem_cons.mpr (.inl desc)) (y11.trans x11)
    h.cached (by have := h.effect.grown.room; omega)).run
    fun z ⟨⟨zpc, zsp, zg⟩, table, effect⟩ => ?_
  rw [yl] at zpc
  rw [ysp, spx] at zsp effect
  rw [yg, gx] at zg
  have seat := h.after (slots := 16) (effect.mono fun r mem => ⟨r, .tail _ mem, .refl r⟩)
    (by decide)
  have stream' : ShaStream.At z.mem ptr [] :=
    GoSink.stream_same stream fun i hi => effect.kept _ (h.owned.safe.2 i hi) fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact (h.owned.frame h.frame (off := 8) (l := 16) (by decide : 8 + 16 ≤ 152)) i hi
  refine .block (skipHit (r := z.regs) (driver.now seat.frame) driver.1 |> from_pc zpc)
    fun q ⟨qpc, qsp, qg, q10, qm⟩ => ?_
  exact next q qpc (qsp.trans zsp) (qg.trans zg) (by rw [q10, qm]; exact table) (by rwa [qm])
    (by rwa [qm])

end BtcLean.Impl.ISA.RV64.HashDriver
