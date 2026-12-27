import BtcLean.Impl.ISA.X86.CacheInsertHeld
import BtcLean.Impl.ISA.X86.CacheLookupPlaces

/-!
  # The places of a new entry of Core's signature cache on x86-64

  Checked claims:
  * The code computes eight places of the entry and stores them in its frame.
    Each place is an index of the table.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheLookup (scaled32)
open CacheTables
open Core (CacheImports CacheTable Locs)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop}

/-- The facts at a point of the function while the frame has the places. -/
structure Placed (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (off : Word)
    (t : State) : Prop extends At p sp fs T I guard back base r off t where
  /-- The entries meet the condition. -/
  held : Kept T P sp t.mem
  /-- The places of the current entry. -/
  locs : Locs T.size (sp + 64#64) 8 t.mem
  /-- The first place. -/
  array : t.regs 6 = sp + 64#64
  /-- The end of the places. -/
  last : t.regs 0 = sp + 96#64
  /-- The array of entries. -/
  slots : t.regs 10 = T.slots

/-- The places are in the frame. -/
theorem places (h : At p sp fs T I guard back base r 76#64 t) (held : Kept T P sp t.mem) :
    CheckedArrives p t (fun u => Placed p sp fs T I guard back base r P 232#64 u ∧
      u.regs 8 = sp + 64#64 ∧ u.regs 11 = sp + 32#64) := by
  obtain ⟨h, object⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have sizeAt := h.world.fields.sizeAt
  have slotsAt := h.world.fields.slotsAt
  have sizeLoad := (h.world.object 232#64 4 (by decide)).1
  have slotsLoad := (h.world.object 208#64 8 (by decide)).1
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object sizeAt slotsAt held
  have done : Changes (spots sp [(64#64, 32)]) mem mem := .refl
  have locs : Locs T.size (sp + 64#64) 0 mem := .nil
  x86_loads code room [top, object, sizeAt, slotsAt]
  x86_hold room done code ex locs with [top, object] :=
    locs.push (by decide) (BitVec.add_zero _).symm (scaled32 small pos _) small
  iterate 6
    x86_hold room done code ex locs with [top, object] :=
      locs.push (by decide) (by rw [BitVec.add_assoc]; rfl) (scaled32 small pos _) small
  refine StackReads.hold room done code ex (by decide) (by decide)
    (locs.push (by decide) (by rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.mul_comm]; exact scaled32 small pos _) small) fun out done code locs => ?_
  x86_loads code room [top] 232
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨keepH.write (fun _ mem => mem)
    ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide), object⟩,
    held.after keepH.world (os := [(64#64, 32)]) (qs := []) (by simpa using done) (by decide)
      (by simp) (by decide), locs, rfl, rfl, rfl⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CacheInsert
