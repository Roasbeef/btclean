import BtcLean.Impl.ISA.X86.ExecuteSigningAssert
import BtcLean.Impl.ISA.X86.HashDriverBlocks
import BtcLean.Impl.ISA.X86.HashDriverStart
import BtcLean.Impl.ISA.X86.ShaCalls

/-!
  # The writer of DoubleHashRaw on x86-64

  The routine turns its digest into an io.Writer. It looks for the method
  table in the cache of the assertion, and it calls the runtime after a miss.

  Checked claims:
  * For every valid cache the routine continues with a method table of the
    digest and with the same frame and digest.
-/

namespace BtcLean.Impl.ISA.X86.HashDriver

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The constants of DoubleHashRaw. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(GoType.digest.base, GoType.digest.image), (btcdAMD64HashITabBase, btcdAMD64HashITab)]

/-- The code of the routine. -/
local notation "here" => btcdAMD64DoubleHashRawBase

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g : Word} {depth e fee cost : Nat}
  {I : Word → Prop} {start first : Memory} {t : State} {post : State → Prop}
  {link base closure ptr : Word}

/-- The method table of the linked digest holds the hash of its type. -/
private theorem typeHash {m : Memory} (tab : Mapped btcdAMD64HashITabBase btcdAMD64HashITab m) :
    ((readLE m (btcdAMD64HashITabBase + 16) 4).truncate 32).zeroExtend 64 = writerAssert.hash := by
  rw [show readLE m (btcdAMD64HashITabBase + 16) 4 = _ from
    BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) tab 16 4 (by decide)]
  decide +kernel

/-- The routine finds or makes the method table. -/
theorem writer (code : ∀ t ∈ texts, Linked p I start t) (user : Canonical p)
    (consts : ∀ t ∈ constants, Constant p I start t)
    (h : Seat p H sp g depth I start first link base closure ptr cost t.mem)
    (stream : ShaStream.At t.mem ptr []) (run : Runs (here + 69) sp g t)
    (calls : ShaCalls p lib H e fee) (deep : 8 + e ≤ depth) (room : cost + fee ≤ H.room first)
    (next : ∀ u, Runs (here + 147) sp g u → writerAssert.Table p H u.mem (u.regs 0) →
      Seat p H sp g depth I start first link base closure ptr (cost + fee) u.mem →
      ShaStream.At u.mem ptr [] → Served p lib post u) : Served p lib post t := by
  have driver := code _ (.head _)
  have some' : 8 ≤ depth := by omega
  have text := driver.now h.frame
  have cell := (h.cached _ (.head _)).1
  have hash := consts (btcdAMD64HashITabBase, btcdAMD64HashITab) (.tail _ (.head _))
  refine .block (loadMask (r := t.regs) (f := t.flags) (fs := t.fsBase) text driver.1
    (user.read cell.2.1) (user.read (h.cached _ (.head _)).2.1.2.1)
    (user.read (hash.1.field 16 4 (by decide : 16 + 4 ≤ btcdAMD64HashITab.size)))
    |> from_pc run.pc) fun u ⟨upc, keep, u1, u2, u3, um⟩ => ?_
  rw [typeHash (hash.now h.frame)] at u3
  rw [← um] at h stream text u1 u2
  obtain ⟨n, probes⟩ := (h.cached _ (.head _)).2.2
  refine .block (probe (H := H) text user driver.1 n u.regs u.flags u.fsBase (by
    rw [u1, u2, u3]
    exact probes) |> from_pc upc) fun x ⟨keep', xm, route⟩ => ?_
  have runs {b : Word} (at_ : x.pc = b) : Runs b sp g x := run.next at_ (keep.trans keep')
  rw [← xm] at h stream text
  rcases route with ⟨xpc, table⟩ | ⟨xpc, x7, x8⟩
  · refine next x (runs xpc) (xm ▸ table) ?_ stream
    exact { h with effect := h.effect.weaken (Nat.le_add_right _ _) }
  have xr := runs xpc
  have object := code (btcdAMD64TypeAssertBase, btcdAMD64TypeAssert) (by simp [texts])
  have top : x.regs 4 = sp - 8 + 8 := by rw [BitVec.sub_add_cancel, xr.stack]
  have write : UserSpan p.writable (sp - 8) 8 := by
    simpa using (user.write (lower h.frame some')).field 0 8 (by decide)
  refine .block (Execute.driverAssert (sp := sp - 8) (r := x.regs) (f := x.flags)
    (fs := x.fsBase) text driver.1 write x7 top |> from_pc xpc)
    fun y ⟨ypc, ysp, _, yg, _, y46, y47, y0, y3, ym⟩ => ?_
  have at_ : Enters btcdAMD64TypeAssertBase (here + 140) sp g x.mem y :=
    ⟨⟨ypc, ysp, yg.trans xr.thread, y46.trans xr.low, y47.trans xr.high⟩, ym⟩
  have hidden := pushed (ret := here + 140) h.frame some'
  rw [← ym] at hidden
  refine (calls.assertion I start y (at_.enter h.frame object deep (by decide) (by decide))
    (by rw [y0]; exact .head _)
    (y3.trans x8) (hidden.cached h.cached) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun z ⟨back, table, effect⟩ => ?_
  have effect' : GoEffect p writerAssert H sp [(sp, 16)] fee x.mem z.mem :=
    at_.effect h.frame some' effect fun r one => by
      obtain rfl := List.mem_singleton.mp one
      refine .inr ⟨_, .head _, 0, ?_, Nat.le_refl 16⟩
      dsimp only
      rw [ysp, BitVec.sub_add_cancel]
      exact (BitVec.add_zero _).symm
  have seat := h.after (slots := 16) (effect'.mono fun r mem => ⟨r, .tail _ mem, .refl r⟩)
    (by decide)
  have stream' : ShaStream.At z.mem ptr [] :=
    GoSink.stream_same stream fun i hi => effect'.kept _ (h.owned.safe.2 i hi) fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      simpa [word] using
        (h.owned.frame h.frame (off := 0) (l := 16) (by decide : 0 + 16 ≤ 152)) i hi
  have zr := at_.back back
  refine .block (skipHit (r := z.regs) (f := z.flags) (fs := z.fsBase) (driver.now seat.frame)
    driver.1 |> from_pc zr.pc) fun q ⟨qpc, keep2, q0, qm⟩ => ?_
  exact next q (zr.next qpc keep2) (by rw [q0, qm]; exact table) (by rwa [qm]) (by rwa [qm])

end BtcLean.Impl.ISA.X86.HashDriver
