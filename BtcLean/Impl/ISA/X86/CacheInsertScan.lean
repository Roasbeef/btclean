import BtcLean.Impl.ISA.X86.CacheInsertKnown

/-!
  # The search in the insertion into Core's signature cache on x86-64

  The code first looks whether the table already has the entry at one of its
  places.

  Checked claims:
  * The search changes no entry and ends at one of two places in the code.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop} {k : Nat}

/-- The code is at an offset of comparison `k`. R8 addresses its place. -/
structure Scan (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (off : Word)
    (k : Nat) (t : State) : Prop extends Placed p sp fs T I guard back base r P off t where
  /-- The current place. -/
  place : t.regs 8 = sp + (64#64 + word (4 * k))
  /-- The current entry. -/
  entry : t.regs 11 = sp + 32#64

/-- The next place. -/
theorem up (lt : k < 8) : 64#64 + word (4 * k) + 4#64 = 64#64 + word (4 * (k + 1)) :=
  (by decide : ∀ k < 8, 64#64 + word (4 * k) + 4#64 = 64#64 + word (4 * (k + 1))) k lt

/-- The end of the places is not a place. -/
theorem ends (lt : k < 8) : sp + 96#64 ≠ sp + (64#64 + word (4 * k)) := fun eq =>
  (by decide : ∀ k < 8, 96#64 ≠ 64#64 + word (4 * k)) k lt ((BitVec.add_right_inj _).mp eq)

/-- After a different entry the search goes to the next place or ends. -/
theorem miss (h : Scan p sp fs T I guard back base r P 376#64 k t) (lt : k < 8) :
    CheckedArrives p t (fun u =>
      (k + 1 < 8 ∧ Scan p sp fs T I guard back base r P 232#64 (k + 1) u) ∨
      Placed p sp fs T I guard back base r P 389#64 u) := by
  obtain ⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, place, entry⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have keepH := h
  have next := up lt
  rw [BitVec.add_assoc] at next
  cache_open h t as q f mem top kept df
  dsimp only at object held locs array last slots place entry
  x86_block code
  x86_norm [place, last, next]
  by_cases more : k + 1 < 8
  · rw [ite_eq_left (by simpa using (ends (sp := sp) more).symm)]
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, ⟨⟨{ keepH with
      site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held, locs, array, last, slots⟩,
      rfl, entry⟩⟩
  · have eight : k + 1 = 8 := by omega
    rw [ite_eq_right (by rw [eight]; simp [word])]
    exact ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨{ keepH with
      site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held, locs, array, last, slots⟩⟩

/-- One comparison goes to the next place or ends the search. -/
theorem compare (h : Scan p sp fs T I guard back base r P 232#64 k t) (lt : k < 8) :
    CheckedArrives p t (fun u =>
      (k + 1 < 8 ∧ Scan p sp fs T I guard back base r P 232#64 (k + 1) u) ∨
      Placed p sp fs T I guard back base r P 389#64 u ∨
      Settled p sp fs T I guard back base r P 328#64 u) := by
  obtain ⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, place, entry⟩ := h
  have inside := locs k lt
  rw [BitVec.add_assoc] at inside
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have load : UserSpan p.readable (sp + (64#64 + word (4 * k))) 4 :=
    room.load (64#64 + word (4 * k)) 4 ((by decide : ∀ k < 8,
      (64#64 + word (4 * k) + BitVec.ofNat 64 32).toNat + 4 ≤ 32 + 200 + 8) k lt)
  obtain ⟨v, value⟩ : ∃ v, readLE t.mem (sp + (64#64 + word (4 * k))) 4 = v := ⟨_, rfl⟩
  rw [value] at inside
  have small := inside.trans h.world.layout.small
  have slot := (h.world.slot inside).1
  have leave {u : State} (go : Scan p sp fs T I guard back base r P 376#64 k u) :
      CheckedArrives p u (fun u =>
        (k + 1 < 8 ∧ Scan p sp fs T I guard back base r P 232#64 (k + 1) u) ∨
        Placed p sp fs T I guard back base r P 389#64 u ∨
        Settled p sp fs T I guard back base r P 328#64 u) :=
    ArrivesWith.mono (mode := some p) (miss go lt) fun _ done => done.imp_right .inl
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held locs array last slots place entry value
  obtain ⟨a, shape⟩ : ∃ a, T.slot v.toNat = a := ⟨_, rfl⟩
  have e0 : v <<< 5 + T.slots = a := by
    rw [Core.CacheIndex.times small, BitVec.add_comm]; exact shape
  have plus (o : Word) : v <<< 5 + (T.slots + o) = a + o := by rw [← BitVec.add_assoc, e0]
  rw [shape] at slot
  have piece (o : Nat) (le : o + 8 ≤ 32) : UserSpan p.readable (a + BitVec.ofNat 64 o) 8 :=
    slot.field o 8 le
  have a0 : UserSpan p.readable a 8 := by simpa using piece 0 (by decide)
  have a1 := piece 8 (by decide)
  have a2 := piece 16 (by decide)
  have a3 := piece 24 (by decide)
  have again {off : Word} {s : Nat → Word} {f : Flags} (pc : here + off = here + 376#64)
      (e4 : s 4 = q 4) (e3 : s 3 = q 3) (e6 : s 6 = q 6) (e0 : s 0 = q 0) (e10 : s 10 = q 10)
      (e8 : s 8 = q 8) (e11 : s 11 = q 11) (ed : s dfSlot = q dfSlot) :
      Scan p sp fs T I guard back base r P 376#64 k ⟨here + off, s, f, mem, fs⟩ :=
    ⟨⟨⟨{ keepH with site := ⟨pc, e4.trans top, fun _ _ => rfl, rfl,
      (congrArg (·.getLsbD 0) ed).trans df⟩ }, e3.trans object⟩,
      held, locs, e6.trans array, e0.trans last, e10.trans slots⟩, e8.trans place, e11.trans entry⟩
  x86_loads code room [place, value, slots, entry, Core.CacheIndex.unsigned small, e0, plus]
  split
  · exact leave (again rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  x86_loads code room [entry]
  split
  · exact leave (again rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · refine ArrivesWith.mono (mode := some p) (known (i := v.toNat) ⟨⟨{ keepH with
      site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held⟩ inside ?_) fun _ done =>
        .inr (.inr done)
    change v = word v.toNat
    simp [word]

/-- The search ends. -/
theorem scanAll (n : Nat) (size : k + (n + 1) = 8)
    (h : Scan p sp fs T I guard back base r P 232#64 k t) :
    CheckedArrives p t (fun u => Placed p sp fs T I guard back base r P 389#64 u ∨
      Settled p sp fs T I guard back base r P 328#64 u) := by
  induction n generalizing k t with
  | zero =>
    refine ArrivesWith.mono (mode := some p) (compare h (by omega)) fun u done => ?_
    rcases done with ⟨more, -⟩ | done
    · omega
    · exact done
  | succ n ih =>
    obtain ⟨user, u, path, ⟨more, go⟩ | done⟩ := compare h (by omega)
    · obtain ⟨-, v, rest, out⟩ := ih (by omega) go
      exact ⟨user, v, path.trans rest, out⟩
    · exact ⟨user, u, path, done⟩

end BtcLean.Impl.ISA.X86.CacheInsert
