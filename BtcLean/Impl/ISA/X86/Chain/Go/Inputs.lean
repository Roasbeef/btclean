import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.X86.Chain.Go.ClockAt
import BtcLean.Impl.ISA.X86.Chain.Go.Database
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Logger

/-!
  # More inputs keep the known objects on x86-64

  A part of a run can have more inputs than the whole run. The facts about the
  objects of the whole run hold in this part, too. The RV64 file proves this for
  the objects that both processors share.

  Checked claims:
  * `logger_more`, `database_more`: the interface values.
  * `header_more`, `clock_more`: a header and the clock.
  * `Ready.forget`: a function that is ready with more inputs is ready with fewer.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Extends Given IndexView)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide

variable {G : Program} {S S' : Given} {a b c i v k t o f : Word} {V : IndexView} {h : BlockHeader}
  {times : Nat → Prop} {r : Nat → Word} {m : Memory} {rs l : List (Word × Nat)} {depth cost : Nat}

/-- A logger. -/
theorem logger_more (e : Extends S S') (h : LogMethod G S v k t o f) :
    LogMethod G S' v k t o f :=
  { h with
    own := e.within h.own
    table := (e.read (h.own.part (by region))).trans h.table
    object := (e.read (h.own.part (by region))).trans h.object
    own' := e.within h.own'
    method := (e.read h.own').trans h.method }

/-- The database. -/
theorem database_more (e : Extends S S') (h : Database G V S i f) : Database G V S' i f := by
  have table : readLE S'.start i 8 = readLE S.start i 8 := e.read (h.own.part (by region))
  have object : readLE S'.start (i + 8#64) 8 = readLE S.start (i + 8#64) 8 :=
    e.read (h.own.part (by region))
  exact {
    shown := h.shown
    own := e.within h.own
    shown' := by rw [table]; exact h.shown'
    own' := by rw [table]; exact e.within h.own'
    method := by rw [table, e.read h.own']; exact h.method
    canonical := h.canonical
    update := by rw [object]; exact h.update }

/-- A block header. -/
theorem header_more (e : Extends S S') (x : HeaderAt G S a h) : HeaderAt G S' a h where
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

/-- The clock. -/
theorem clock_more (e : Extends S S') (h : ClockAt G S b c times) : ClockAt G S' b c times :=
  { h with
    own := e.within h.own
    table := (e.read (h.own.part (by region))).trans h.table
    object := (e.read (h.own.part (by region))).trans h.object }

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

end BtcLean.Impl.ISA.X86.Go
