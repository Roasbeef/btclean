import BtcLean.Impl.ISA.RV64.Chain.Narrow
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Sealed

/-!
  # Runs that do not write sealed bytes on RV64

  A proof about a function can assume that some bytes are never written. The same
  run is then also a run of the program that may write these bytes. So functions that
  only read an object can use its description after the program has built it.

  Checked claims:
  * `leads_unsealed`: a run without stores to the sealed bytes is a run.
  * `Host.sealed`, `sealed_bytes`, `sealed_compare`: the surroundings are the same for
    such a run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib inner : Library} {S : List (Word × Nat)} {s : State}
  {post : State → Prop} {m heap : Memory} {cell : Word}

/-- The calls whose replies keep the sealed bytes. -/
def _root_.BtcLean.Impl.ISA.Library.sealed (lib : Library) (p : Permissions)
    (S : List (Word × Nat)) : Library where
  ready s := lib.ready s ∧ ∀ t, lib.reply s t → Frozen (p.sealed S) s.mem t.mem
  reply := lib.reply

/-- A sealed run has fewer rights. -/
theorem sealed_within : Within (p.sealed S) p := ⟨fun _ h => h, fun _ h => h, fun _ h => h.1⟩

/-- A run without stores to the sealed bytes is a run. -/
theorem leads_unsealed (h : Leads (p.sealed S) (lib.sealed p S) s post) : Leads p lib s post :=
  h (fun s => Leads p lib s post) (fun _ => .done)
    (fun _ _ path => Served.code (Relation.ReflTransGen.mono (fun _ _ => sealed_within.step) _ _
      path))
    fun _ ready some => .call ready.1 some

/-- Bytes that the run does not write are bytes that a sealed run does not write. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Wide.Frozen.unsealed (h : Frozen (p.sealed S) m heap) :
    Frozen p m heap :=
  fun x no => h x fun yes => no yes.1

/-- A part of the library that keeps the sealed bytes is available in a sealed run. -/
theorem covers_sealed (cover : lib.Covers inner)
    (keep : ∀ s t, inner.ready s → inner.reply s t → Frozen (p.sealed S) s.mem t.mem) :
    (lib.sealed p S).Covers inner := fun s ready => by
  obtain ⟨yes, live, allowed⟩ := cover s ready
  exact ⟨⟨yes, fun t reply => keep s t ready (allowed t reply)⟩, live, allowed⟩

/-- `memcpy` and `memset` in a sealed run. -/
theorem sealed_bytes (cover : lib.Covers (byteLibrary p)) :
    (lib.sealed p S).Covers (byteLibrary (p.sealed S)) :=
  covers_sealed (sealed_within.bytes cover) fun _ _ => byteLibrary_frozen

/-- `memcmp` in a sealed run. -/
theorem sealed_compare (cover : lib.Covers (compareLibrary p)) :
    (lib.sealed p S).Covers (compareLibrary (p.sealed S)) := by
  refine covers_sealed (fun s ⟨at_, ⟨one, two, three, four⟩, rest⟩ =>
    cover s ⟨at_, ⟨one, two, three, four.1, fun i lt => (four.2 i lt).1⟩, rest⟩)
    fun s t ready reply => changes_frozen reply.2.1 (by simpa using ready.2.1.2.2.2)

/-- The guard and the library in a sealed run. -/
theorem Host.sealed (host : Host p lib cell m) :
    Host (p.sealed S) (lib.sealed p S) cell m where
  slot := host.slot
  slotFixed x hit write := host.slotFixed x hit write.1
  slotValue := host.slotValue
  guard := host.guard
  guardFixed x hit write := host.guardFixed x hit write.1
  keep _ t ready reply := ready.2 t reply
  bytes := sealed_bytes host.bytes
  null := host.null

/-- The code in a sealed run. -/
theorem linked_sealed {ι : Type} {images : ι → CodeImage} (code : Linked p images m) :
    Linked (p.sealed S) images m := fun i => code i

end BtcLean.Impl.ISA.RV64.Chain
