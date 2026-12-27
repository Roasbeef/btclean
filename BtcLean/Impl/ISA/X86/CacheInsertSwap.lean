import BtcLean.Impl.ISA.X86.CacheInsertFill
import BtcLean.Impl.ISA.X86.CacheInsertPick

/-!
  # The swap of two entries of Core's signature cache on x86-64

  If no place is free, the insertion puts the current entry at one of its
  places. The entry that was there becomes the current entry.

  Checked claims:
  * After the write every entry of the table meets the condition.
  * The registers have the words of an entry that meets the condition.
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

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop} {n j : Nat}

/-- Four values are the words of an entry that meets the condition. -/
def Words (P : List UInt8 → Prop) (v0 v1 v2 v3 : Word) : Prop :=
  ∃ m a, P (argument m a 32#64) ∧ v0 = readLE m a 8 ∧ v1 = readLE m (a + 8#64) 8 ∧
    v2 = readLE m (a + 16#64) 8 ∧ v3 = readLE m (a + 24#64) 8

/-- The current entry is in the table, and the registers have the old one. The
old entry was at place `i`. -/
structure Swapped (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (n : Nat)
    (i : Nat) (t : State) : Prop extends Settled p sp fs T I guard back base r P 588#64 t where
  /-- The place is in the table. -/
  inside : i < T.size
  /-- The place. -/
  index : t.regs 2 = word i
  /-- The offset of the word with its age. -/
  row : t.regs 5 = (word i).sshiftRight 6
  /-- The old entry. -/
  words : Words P (t.regs 12) (t.regs 13) (t.regs 8) (t.regs 9)
  /-- The first place. -/
  array : t.regs 6 = sp + 64#64
  /-- The end of the places. -/
  last : t.regs 0 = sp + 96#64
  /-- The number of moves. -/
  turn : readLE t.mem (sp + 15#64) 1 = word n

/-- The swap. -/
theorem swap (h : Round p sp fs T I guard back base r P n 541#64 t) (few : j < 8)
    (index : t.regs 2 = word j) :
    CheckedArrives p t (fun u => ∃ i, Swapped p sp fs T I guard back base r P n i u) := by
  obtain ⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, one, two, three, four, turn⟩ := h
  have inside := locs j few
  rw [BitVec.add_assoc] at inside
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have load : UserSpan p.readable (sp + (64#64 + word (4 * j))) 4 :=
    room.load (64#64 + word (4 * j)) 4 ((by decide : ∀ k < 8,
      (64#64 + word (4 * k) + BitVec.ofNat 64 32).toNat + 4 ≤ 32 + 200 + 8) j few)
  obtain ⟨v, value⟩ : ∃ v, readLE t.mem (sp + (64#64 + word (4 * j))) 4 = v := ⟨_, rfl⟩
  rw [value] at inside
  have small := inside.trans h.world.layout.small
  have slot := h.world.slot inside
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held slots index one two three four value turn
  obtain ⟨a, shape⟩ : ∃ a, T.slot v.toNat = a := ⟨_, rfl⟩
  have e0 : v <<< 5 + T.slots = a := by
    rw [Core.CacheIndex.times small, BitVec.add_comm]
    exact shape
  have plus (o : Word) : v <<< 5 + (T.slots + o) = a + o := by rw [← BitVec.add_assoc, e0]
  have write : UserSpan p.writable a 32 := shape ▸ slot.2.1
  have read : UserSpan p.readable a 32 := shape ▸ slot.1
  have a0 : UserSpan p.readable a 8 := by simpa using read.field 0 8 (by decide)
  have a1 : UserSpan p.readable (a + 8#64) 8 := read.field 8 8 (by decide)
  have a2 : UserSpan p.readable (a + 16#64) 8 := read.field 16 8 (by decide)
  have a3 : UserSpan p.readable (a + 24#64) 8 := read.field 24 8 (by decide)
  have way : word j <<< 2 = word (4 * j) :=
    (by decide : ∀ j < 8, word j <<< 2 = word (4 * j)) j few
  have flip := BitVec.add_comm (word (4 * j)) 64#64
  x86_loads code room [top, index, slots, way, flip, value, Core.CacheIndex.unsigned small, e0,
    plus] 588
  refine store_next code ex (write.field 24 8 (by decide)) fun code => ?_
  x86_loads code room [e0] 588
  refine vector_next code ex (by simpa using write.field 0 16 (by decide)) fun code => ?_
  x86_loads code room [e0] 588
  refine store_next code ex (write.field 16 8 (by decide)) fun code => ?_
  have copied : argument (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 mem (a + 24#64) (q 15)) a
      (q 16)) (a + 8#64) (q 17)) (a + 16#64) (q 7)) a 32#64 = argument mem (sp + 32#64) 32#64 := by
    refine entryWords ?_ ?_ ?_ ?_ <;> stack_reads <;>
      simp only [BitVec.add_assoc, BitVec.reduceAdd, one, two, three, four]
  have keep := entryStep (entryStep (entryTop (entryStep (a := a) (m := mem) .refl 24#64 (q 15)
    (by decide)) (q 16)) 8#64 (q 17) (by decide)) 16#64 (q 7) (by decide)
  have old := held.sound v.toNat inside
  subst shape
  have wide := keep.parts (qs := spots sp [] ++ [T.slotRange]) fun x mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨T.slotRange, by simp, CacheTable.slot_part keepH.world.layout inside⟩
  have back : v = word v.toNat := by simp [word]
  have still := wide.read (n := 1) (clearFrame keepH.world 15#64 1 (by simp [CacheTable.moving])
    (by decide) (by simp))
  exact ⟨by dsimp only; decide, _, .refl, v.toNat, ⟨⟨⟨keepH.next (fun _ mem => mem)
    ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ wide (by simp) (by simp [CacheTable.moving]), object⟩,
    held.put keepH.world keep inside (by rw [copied]; exact held.entry)⟩, inside, back,
    congrArg (·.sshiftRight 6) back, ⟨mem, _, old, rfl, rfl, rfl, rfl⟩, array, last,
    still.trans turn⟩⟩

end BtcLean.Impl.ISA.X86.CacheInsert
