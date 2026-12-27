import BtcLean.Impl.ISA.RV64.Chain.Go.BigGlobal
import BtcLean.Impl.ISA.RV64.Chain.Go.ClockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Database
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Table
import BtcLean.Impl.ISA.RV64.Chain.Go.VersionsAt

/-!
  # More inputs keep the known objects

  A part of a run can have more inputs than the whole run. All facts about the
  objects of the whole run hold in this part, too.

  Checked claims:
  * `Extends.constant`, `Extends.table`, `Extends.global`: the constants of the
    binary and the global integers.
  * `Extends.logger`, `Extends.database`: the interface values.
  * `Extends.header`, `Extends.site`, `Extends.clock`: a header, the pointers to
    the index and to the view, and the clock.
  * `Extends.params`, `Extends.network`, `Extends.versions`: the parameters of
    the chain.
  * `Ready.forget`: a function that is ready with more inputs is ready with fewer.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

variable {G : Program} {S S' : Given} {a b c d i v k t o f : Word} {bytes : Array (BitVec 8)}
  {V : IndexView} {h : BlockHeader} {times : Nat → Prop} {p : PowParams} {len cap : Nat} {z : Int}
  {w : HeaderVersionParams} {r : Nat → Word} {m : Memory} {rs l : List (Word × Nat)}
  {depth cost : Nat}

/-- A constant of the binary. -/
theorem Extends.constant (e : Extends S S') (h : Constant S a bytes) : Constant S' a bytes :=
  ⟨e.within h.own, fun j lt => (e.same _ (h.own _ (hits_offset lt))).trans (h.mapped j lt)⟩

/-- A table of the binary. -/
theorem Extends.table (e : Extends S S') (h : Table G S a bytes) : Table G S' a bytes :=
  ⟨e.constant h.constant, h.shown⟩

/-- A global integer. -/
theorem Extends.global (e : Extends S S') (h : BigGlobal G S a b d len cap z) :
    BigGlobal G S' a b d len cap z :=
  ⟨h.shown, e.within h.own, (e.read h.own).trans h.ptr, e.big h.big⟩

/-- A logger. -/
theorem Extends.logger (e : Extends S S') (h : LogMethod G S v k t o f) :
    LogMethod G S' v k t o f :=
  { h with
    own := e.within h.own
    table := (e.read (h.own.part (by region))).trans h.table
    object := (e.read (h.own.part (by region))).trans h.object
    own' := e.within h.own'
    method := (e.read h.own').trans h.method }

/-- The database. -/
theorem Extends.database (e : Extends S S') (h : Database G V S i f) : Database G V S' i f := by
  have table : readLE S'.start i 8 = readLE S.start i 8 := e.read (h.own.part (by region))
  have object : readLE S'.start (i + 8#64) 8 = readLE S.start (i + 8#64) 8 :=
    e.read (h.own.part (by region))
  exact {
    shown := h.shown
    own := e.within h.own
    shown' := by rw [table]; exact h.shown'
    own' := by rw [table]; exact e.within h.own'
    method := by rw [table, e.read h.own']; exact h.method
    even := h.even
    update := by rw [object]; exact h.update }

/-- The pointers to the block index and to the view. -/
theorem Extends.site (e : Extends S S') (h : HeaderSite G S b i v) : HeaderSite G S' b i v :=
  { h with
    own := e.within h.own
    index := (e.read (h.own.part (by region))).trans h.index
    view := (e.read (h.own.part (by region))).trans h.view }

/-- A block header. -/
theorem Extends.header (e : Extends S S') (x : HeaderAt G S a h) : HeaderAt G S' a h where
  shown := x.shown
  own := e.within x.own
  version := (e.read (x.own.part (by region))).trans x.version
  previous := e.text x.previous
  root := e.text x.root
  nanos := (e.read (x.own.part (by region))).trans x.nanos
  time := (e.read (x.own.part (by region))).trans x.time
  zone := by rw [e.read (x.own.part (by region))]; exact x.zone
  bits := (e.read (x.own.part (by region))).trans x.bits
  nonce := (e.read (x.own.part (by region))).trans x.nonce

/-- The parameters of a chain. -/
theorem Extends.params (e : Extends S S') (h : ParamsAt G S a p) : ParamsAt G S' a p :=
  { h with
    own := e.within h.own
    limit := by
      obtain ⟨d, len, cap, big⟩ := h.limit
      rw [e.read (h.own.part (by region))]
      exact ⟨d, len, cap, e.big big⟩
    bits := (e.read (h.own.part (by region))).trans h.bits
    fixed := (e.read (h.own.part (by region))).trans h.fixed
    first := (e.read (h.own.part (by region))).trans h.first
    timespan := (e.read (h.own.part (by region))).trans h.timespan
    minimum := (e.read (h.own.part (by region))).trans h.minimum
    late := fun min => (e.read (h.own.part (by region))).trans (h.late min) }

/-- The parameters of the difficulty. -/
theorem Extends.network (e : Extends S S') (h : NetworkAt G S a p) : NetworkAt G S' a p :=
  { h with
    field := e.within h.field
    own := e.within h.own
    params := by rw [e.read h.field]; exact e.params h.params
    least := (e.read (h.own.part (by region))).trans h.least
    most := (e.read (h.own.part (by region))).trans h.most
    interval := (e.read (h.own.part (by region))).trans h.interval }

/-- The heights of the versions. -/
theorem Extends.versions (e : Extends S S') (x : ParamsAt G S a p) (h : VersionsAt S a w) :
    VersionsAt S' a w where
  two := (e.read (x.own.part (by region))).trans h.two
  three := (e.read (x.own.part (by region))).trans h.three
  four := (e.read (x.own.part (by region))).trans h.four
  small := h.small

/-- The clock. -/
theorem Extends.clock (e : Extends S S') (h : ClockAt G S b c times) : ClockAt G S' b c times :=
  { h with
    own := e.within h.own
    table := (e.read (h.own.part (by region))).trans h.table
    object := (e.read (h.own.part (by region))).trans h.object }

/-- The runtime can serve calls that rely on fewer inputs. -/
theorem World.fewer (h : World G S' m) (e : Extends S S')
    (guard : Within S.I (G.thread + 16#64, 8)) : World G S m where
  still x own := (h.still x (e.sub x own)).trans (e.same x own)
  live x own := h.live x (e.sub x own)
  plain x own := h.plain x (e.sub x own)
  off x own := h.off x (e.sub x own)
  stack := h.stack
  guard := h.guard
  guard_in := guard
  tidy := h.tidy

/-- A function that is ready with more inputs is ready with fewer inputs. -/
theorem Ready.forget (h : Ready G S' r m rs l depth cost) (e : Extends S S')
    (guard : Within S.I (G.thread + 16#64, 8)) : Ready G S r m rs l depth cost :=
  { h with
    world := h.world.fewer e guard
    stack := { h.stack with
      bound := by
        rw [← e.read guard]
        exact h.stack.bound }
    able := fun s mem x hit =>
      ⟨(h.able s mem x hit).1, (h.able s mem x hit).2.1, fun own =>
        (h.able s mem x hit).2.2 (e.sub x own)⟩ }

end BtcLean.Impl.ISA.RV64.Go
