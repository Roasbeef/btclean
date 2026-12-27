import BtcLean.Impl.ISA.X86.CacheInsertPlaces

/-!
  # An entry that Core's signature cache already has on x86-64

  Checked claims:
  * For a known entry the insertion clears the mark and sets the age.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open StackBlock (Within spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop} {i : Nat}

/-- The insertion is over and the entries meet the condition. -/
structure Settled (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (off : Word)
    (t : State) : Prop extends At p sp fs T I guard back base r off t where
  /-- The entries meet the condition. -/
  held : Kept T P sp t.mem

/-- The facts survive writes to the marks, the ages, the counter and the lock. -/
theorem Settled.side {off next : Word} {u : State} {qs : List (Word × Nat)}
    (h : Settled p sp fs T I guard back base r P off t)
    (site : CallSite sp fs u.regs (here + next) u)
    (object : u.regs 3 = T.place + 208#64) (keep : Changes qs t.mem u.mem)
    (sub : ∀ x ∈ qs, ∃ y ∈ CacheInsert.side T, Part x y) :
    Settled p sp fs T I guard back base r P next u := by
  have wide : Changes (spots sp [] ++ CacheInsert.side T) t.mem u.mem :=
    keep.parts fun x mem => by simpa [spots] using sub x mem
  exact ⟨⟨h.body.next (fun _ mem => mem) site wide (by simp) side_moving, object⟩,
    h.held.after h.body.world wide (by simp [Within]) (fun _ mem => mem) (by simp)⟩

/-- The mark of an entry is one of these ranges. -/
theorem mark_side (l : T.Layout) (lt : i < T.size) :
    ∀ x ∈ [(T.marks + word (i / 8), 1)], ∃ y ∈ side T, Part x y := fun x mem => by
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨T.markRange, by simp, CacheTable.mark_part l lt⟩

/-- So is its age. -/
theorem epoch_side (l : T.Layout) (lt : i < T.size) :
    ∀ x ∈ [(T.epochs + word (8 * (i / 64)), 8)], ∃ y ∈ side T, Part x y := fun x mem => by
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨T.epochRange, by simp, CacheTable.epoch_part l lt⟩

/-- The code clears the mark. -/
theorem unmark (h : Settled p sp fs T I guard back base r P 288#64 t) (lt : i < T.size)
    (index : t.regs 5 = word i) :
    CheckedArrives p t (fun u => Settled p sp fs T I guard back base r P 308#64 u ∧
      u.regs 5 = word i) := by
  have all := h
  obtain ⟨⟨h, object⟩, held⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have small := h.world.layout.small
  have marks := h.world.fields.marksAt
  have mark := h.world.mark lt
  have load := (h.world.object 240#64 8 (by decide)).1
  cache_open h t as q f mem top kept df
  dsimp only at object index marks held
  have flat := Core.CacheIndex.flat (lt.trans small)
  have byte : word i >>> 3 = word (i / 8) := by
    rw [Core.CacheIndex.byte, Core.CacheIndex.value (lt.trans small)]
  x86_loads code room [object, index, marks, flat, byte]
  exact ⟨mark, by dsimp only; decide, _, .refl, all.side ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ object
    storeLE_changes (mark_side all.body.world.layout lt), index⟩

/-- The code sets the age. -/
theorem renew (h : Settled p sp fs T I guard back base r P 308#64 t) (lt : i < T.size)
    (index : t.regs 5 = word i) :
    CheckedArrives p t (Settled p sp fs T I guard back base r P 328#64) := by
  have all := h
  obtain ⟨⟨h, object⟩, held⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have small := h.world.layout.small
  have ages := h.world.fields.epochsAt
  have age := h.world.epoch lt
  have load := (h.world.object 248#64 8 (by decide)).1
  cache_open h t as q f mem top kept df
  dsimp only at object index ages held
  have place : (word i).sshiftRight 6 <<< 3 = word (8 * (i / 64)) :=
    Core.CacheIndex.signed (lt.trans small)
  x86_loads code room [object, index, ages, place]
  exact ⟨age, by dsimp only; decide, _, .refl, all.side ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ object
    storeLE_changes (epoch_side all.body.world.layout lt)⟩

/-- Both steps. -/
theorem known (h : Settled p sp fs T I guard back base r P 288#64 t) (lt : i < T.size)
    (index : t.regs 5 = word i) :
    CheckedArrives p t (Settled p sp fs T I guard back base r P 328#64) := by
  obtain ⟨low, u, path, h, index⟩ := unmark h lt index
  obtain ⟨-, v, rest, done⟩ := renew h lt index
  exact ⟨low, v, path.trans rest, done⟩

end BtcLean.Impl.ISA.X86.CacheInsert
