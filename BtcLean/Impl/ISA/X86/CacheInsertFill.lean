import BtcLean.Impl.ISA.X86.CacheInsertFree

/-!
  # The write to a free place of Core's signature cache on x86-64

  The code copies the entry to a marked place, clears the mark and sets the
  age.

  Checked claims:
  * After the write every entry of the table meets the condition.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open ShaReply (argument)
open StackBlock (Within spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back a b : Word}
  {base m heap : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop} {k n i : Nat}

/-- A store to a part of an entry changes only the entry. -/
theorem entryStep (h : Changes [(a, 32)] m heap) (o v : Word) (fit : o.toNat + 8 ≤ 32) :
    Changes [(a, 32)] m (storeLE 8 heap (a + o) v) :=
  h.trans (storeLE_changes.parts fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    have := Part.offsets (sp := a) (o := o) (n := 8) (b := 0#64) (k := 32)
      (by rwa [BitVec.sub_zero])
    exact ⟨(a, 32), by simp, by rwa [BitVec.add_zero] at this⟩)

/-- A store to the first word changes only the entry. -/
theorem entryTop (h : Changes [(a, 32)] m heap) (v : Word) :
    Changes [(a, 32)] m (storeLE 8 heap a v) := by
  have := entryStep h 0#64 v (by decide)
  rwa [BitVec.add_zero] at this

/-- Two entries with the same four words are equal. -/
theorem entryWords (w0 : readLE m a 8 = readLE heap b 8)
    (w1 : readLE m (a + 8#64) 8 = readLE heap (b + 8#64) 8)
    (w2 : readLE m (a + 16#64) 8 = readLE heap (b + 16#64) 8)
    (w3 : readLE m (a + 24#64) 8 = readLE heap (b + 24#64) 8) :
    argument m a 32#64 = argument heap b 32#64 := by
  refine argument_quad.mpr fun i lt => ?_
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero, w0, w1, w2, w3]

/-- The entry goes to the free place. -/
theorem fill (h : Found p sp fs T I guard back base r P n i t) :
    CheckedArrives p t (fun u => Settled p sp fs T I guard back base r P 904#64 u ∧
      u.regs 9 = word i ∧ u.regs 2 = word i ∧ u.regs 8 = word (i / 8)) := by
  obtain ⟨⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, one, two, three, four, turn⟩, inside,
    index, byte⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have small := h.world.layout.small
  have slot := h.world.slot inside
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held slots index byte one two three four
  have flat := Core.CacheIndex.flat (inside.trans small)
  obtain ⟨a, shape⟩ : ∃ a, T.slot i = a := ⟨_, rfl⟩
  have value : (word i).toNat = i := Core.CacheIndex.value (inside.trans small)
  have e0 : word i <<< 5 + T.slots = a := by
    rw [Core.CacheIndex.times (by rw [value]; exact inside.trans small), value, BitVec.add_comm]
    exact shape
  have plus (o : Word) : word i <<< 5 + (T.slots + o) = a + o := by rw [← BitVec.add_assoc, e0]
  have write : UserSpan p.writable a 32 := shape ▸ slot.2.1
  x86_loads code room [index, slots, flat, e0, plus] 904
  refine store_next code ex (write.field 16 8 (by decide)) fun code => ?_
  x86_loads code room [e0] 904
  refine store_next code ex (write.field 24 8 (by decide)) fun code => ?_
  x86_loads code room [e0] 904
  refine vector_next code ex (by simpa using write.field 0 16 (by decide)) fun code => ?_
  have copied : argument (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 mem (a + 16#64) (q 7))
      (a + 24#64) (q 15)) a (q 16)) (a + 8#64) (q 17)) a 32#64 =
        argument mem (sp + 32#64) 32#64 := by
    refine entryWords ?_ ?_ ?_ ?_ <;> stack_reads <;>
      simp only [BitVec.add_assoc, BitVec.reduceAdd, one, two, three, four]
  have keep := entryStep (entryTop (entryStep (entryStep (a := a) (m := mem) .refl 16#64 (q 7)
    (by decide)) 24#64 (q 15) (by decide)) (q 16)) 8#64 (q 17) (by decide)
  subst shape
  have wide := keep.parts (qs := spots sp [] ++ [T.slotRange]) fun x mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨T.slotRange, by simp, CacheTable.slot_part keepH.world.layout inside⟩
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨keepH.next (fun _ mem => mem)
    ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ wide (by simp) (by simp [CacheTable.moving]), object⟩,
    held.put keepH.world keep inside (by rw [copied]; exact held.entry)⟩, index, rfl, byte⟩

/-- The code clears the mark of the filled place. -/
theorem fillMark (h : Settled p sp fs T I guard back base r P 904#64 t) (lt : i < T.size)
    (one : t.regs 9 = word i) (two : t.regs 2 = word i) (byte : t.regs 8 = word (i / 8)) :
    CheckedArrives p t (fun u => Settled p sp fs T I guard back base r P 922#64 u ∧
      u.regs 9 = word i ∧ u.regs 2 = word i) := by
  have all := h
  obtain ⟨⟨h, object⟩, held⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have marks := h.world.fields.marksAt
  have mark := h.world.mark lt
  have load := (h.world.object 240#64 8 (by decide)).1
  cache_open h t as q f mem top kept df
  dsimp only at object marks held one two byte
  x86_loads code room [object, marks, byte] 922
  exact ⟨mark, by dsimp only; decide, _, .refl, all.side ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ object
    storeLE_changes (mark_side all.body.world.layout lt), one, two⟩

/-- The code sets or clears the age of the filled place. -/
theorem fillAge (h : Settled p sp fs T I guard back base r P 922#64 t) (lt : i < T.size)
    (one : t.regs 9 = word i) (two : t.regs 2 = word i) :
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
  dsimp only at object ages held one two
  have place : (word i).sshiftRight 6 <<< 3 = word (8 * (i / 64)) :=
    Core.CacheIndex.signed (lt.trans small)
  x86_loads code room [object, one, two, ages, place]
  have done {o : Word} {s : Nat → Word} {f : Flags} {heap : Memory} (pc : here + o = here + 328#64)
      (e4 : s 4 = sp) (e3 : s 3 = T.place + 208#64) (ed : s dfSlot = q dfSlot)
      (keep : Changes [(T.epochs + word (8 * (i / 64)), 8)] mem heap) :
      Settled p sp fs T I guard back base r P 328#64 ⟨here + o, s, f, heap, fs⟩ :=
    all.side ⟨pc, e4, fun _ _ => rfl, rfl, (congrArg (·.getLsbD 0) ed).trans df⟩ e3 keep
      (epoch_side all.body.world.layout lt)
  split
  · x86_loads code room [ages] 328
    refine ⟨age, (storeAway age.2 code ex fun heap keep code => ?_).2⟩
    x86_block code 328
    exact ⟨by dsimp only; decide, _, .refl, done rfl top object rfl keep⟩
  · x86_loads code room [ages] 328
    refine ⟨age, (storeAway age.2 code ex fun heap keep code => ?_).2⟩
    x86_block code 328
    exact ⟨by dsimp only; decide, _, .refl, done rfl top object rfl keep⟩

/-- The insertion ends at a free place. -/
theorem filled (h : Found p sp fs T I guard back base r P n i t) :
    CheckedArrives p t (Settled p sp fs T I guard back base r P 328#64) := by
  have lt := h.inside
  obtain ⟨low, u, path, h, one, two, byte⟩ := fill h
  obtain ⟨-, v, path2, h, one, two⟩ := fillMark h lt one two byte
  obtain ⟨-, w, path3, done⟩ := fillAge h lt one two
  exact ⟨low, w, (path.trans path2).trans path3, done⟩

end BtcLean.Impl.ISA.X86.CacheInsert
