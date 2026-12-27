import BtcLean.Impl.ISA.X86.CacheInsertFound

/-!
  # The search for a free place in Core's signature cache on x86-64

  Each round of the insertion looks at the marks of the eight places. If no
  place is free, the round moves an old entry.

  Checked claims:
  * The search changes nothing. It ends at a free place of the table or after
    the last place.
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
  {base : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop} {k n : Nat}

/-- The code is at an offset of the search with place `k`. -/
structure Search (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (P : List UInt8 → Prop) (n : Nat)
    (k : Nat) (t : State) : Prop extends Round p sp fs T I guard back base r P n 434#64 t where
  /-- The marks. -/
  marks : t.regs 13 = T.marks
  /-- The current place. -/
  place : t.regs 12 = sp + (64#64 + word (4 * k))

/-- The first round starts if a move is allowed. -/
theorem first (h : Placed p sp fs T I guard back base r P 389#64 t) :
    CheckedArrives p t (fun u => Settled p sp fs T I guard back base r P 328#64 u ∨
      0 < T.depth.toNat ∧ Round p sp fs T I guard back base r P 0 427#64 u) := by
  obtain ⟨⟨h, object⟩, held, locs, array, last, slots⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have depthAt := h.world.fields.depthAt
  have load := (h.world.object 296#64 1 (by decide)).1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held locs array last slots depthAt
  have byte : T.depth < 256#64 := by
    rw [← depthAt]
    exact Core.read_byte _ _
  x86_loads code room [object, depthAt]
  by_cases none : T.depth = 0
  · rw [ite_eq_left (by rw [none]; rfl)]
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨⟨{ keepH with
      site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held⟩⟩
  · have some : 0 < T.depth.toNat := by
      rcases Nat.eq_zero_or_pos T.depth.toNat with zero | pos
      · exact absurd (BitVec.eq_of_toNat_eq zero) none
      · exact pos
    rw [ite_eq_right (by rw [beq_iff_eq]; intro same; exact none (by bv_decide))]
    x86_loads code room [top]
    refine StackReads.hold (os := [(15#64, 1)]) (J := fun m => readLE m (sp + 15#64) 1 = word 0)
      room .refl code ex (by decide) (by decide) (StackReads.one ..) fun out done code turn => ?_
    have keep : Changes (spots sp [(15#64, 1)] ++ []) mem out := by simpa using done
    have world := keepH.world.within done (by decide)
    x86_loads code room [top] 427
    exact ⟨by dsimp only; decide, _, .refl, .inr ⟨some, ⟨⟨⟨keepH.write (fun _ mem => mem)
      ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide), object⟩,
      held.after keepH.world keep (by decide) (by simp) (by decide),
      locs.after keep (clearFrame keepH.world _ _ (by simp) (by decide) (by decide)), array, last,
      slots⟩, rfl, rfl, rfl, rfl, turn⟩⟩⟩

/-- The search starts. -/
theorem searchStart (h : Round p sp fs T I guard back base r P n 427#64 t) :
    CheckedArrives p t (Search p sp fs T I guard back base r P n 0) := by
  obtain ⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, one, two, three, four, turn⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have marks := h.world.fields.marksAt
  have load := (h.world.object 240#64 8 (by decide)).1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object marks array
  x86_loads code room [object, marks] 434
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨⟨⟨{ keepH with
    site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held, locs, array, last, slots⟩,
    one, two, three, four, turn⟩, rfl, array⟩⟩

/-- The code looks at the mark of one place. -/
theorem searchStep (h : Search p sp fs T I guard back base r P n k t) (lt : k < 8) :
    CheckedArrives p t (fun u =>
      (k + 1 < 8 ∧ Search p sp fs T I guard back base r P n (k + 1) u) ∨
      Round p sp fs T I guard back base r P n 475#64 u ∨
      ∃ i, Found p sp fs T I guard back base r P n i u) := by
  obtain ⟨⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, one, two, three, four, turn⟩, marks,
    place⟩ := h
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
  have mark := (h.world.mark inside).1
  have next := up lt
  rw [BitVec.add_assoc] at next
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held locs array last slots place marks value one two three four turn
  x86_loads code room [place, value, marks, Core.CacheIndex.unsigned small, Core.CacheIndex.byte]
  split
  · exact ⟨by dsimp only; decide, _, .refl, .inr (.inr ⟨v.toNat, ⟨⟨⟨{ keepH with
      site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held, locs, array, last, slots⟩,
      one, two, three, four, turn⟩, inside, by simp [word, put_apply], rfl⟩)⟩
  · x86_loads code room [place, last, next]
    by_cases more : k + 1 < 8
    · rw [ite_eq_left (by simpa using (ends (sp := sp) more).symm)]
      exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, ⟨⟨⟨{ keepH with
        site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held, locs, array, last, slots⟩,
        one, two, three, four, turn⟩, marks, rfl⟩⟩
    · have eight : k + 1 = 8 := by omega
      rw [ite_eq_right (by rw [eight]; simp [word])]
      exact ⟨by dsimp only; decide, _, .refl, .inr (.inl ⟨⟨⟨{ keepH with
        site := ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ }, object⟩, held, locs, array, last, slots⟩,
        one, two, three, four, turn⟩)⟩

/-- The search ends. -/
theorem searchAll (m : Nat) (size : k + (m + 1) = 8)
    (h : Search p sp fs T I guard back base r P n k t) :
    CheckedArrives p t (fun u => Round p sp fs T I guard back base r P n 475#64 u ∨
      ∃ i, Found p sp fs T I guard back base r P n i u) := by
  induction m generalizing k t with
  | zero =>
    refine ArrivesWith.mono (mode := some p) (searchStep h (by omega)) fun u done => ?_
    rcases done with ⟨more, -⟩ | done
    · omega
    · exact done
  | succ m ih =>
    obtain ⟨user, u, path, ⟨more, go⟩ | done⟩ := searchStep h (by omega)
    · obtain ⟨-, v, rest, out⟩ := ih (by omega) go
      exact ⟨user, v, path.trans rest, out⟩
    · exact ⟨user, u, path, done⟩

end BtcLean.Impl.ISA.X86.CacheInsert
