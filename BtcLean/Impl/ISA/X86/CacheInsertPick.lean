import BtcLean.Impl.ISA.X86.CacheInsertFree

/-!
  # The choice of an old entry in Core's signature cache on x86-64

  If no place is free, the insertion looks for the last place that it filled
  and takes the next one.

  Checked claims:
  * The code chooses one of the eight places and changes nothing.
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
  {base : Memory} {r : Nat → Word} {t u : State} {P : List UInt8 → Prop} {k n : Nat}

/-- The registers that a round needs. -/
def Same (s q : Nat → Word) : Prop :=
  (s 0 = q 0 ∧ s 3 = q 3 ∧ s 4 = q 4 ∧ s 6 = q 6 ∧ s 7 = q 7) ∧
    s 10 = q 10 ∧ s 15 = q 15 ∧ s 16 = q 16 ∧ s 17 = q 17 ∧ s dfSlot = q dfSlot

/-- The facts of a round at another offset with the same memory. -/
theorem Round.same {off next : Word} (h : Round p sp fs T I guard back base r P n off t)
    (pc : u.pc = here + next) (mem : u.mem = t.mem) (tls : u.fsBase = fs)
    (regs : Same u.regs t.regs) : Round p sp fs T I guard back base r P n next u := by
  obtain ⟨⟨⟨⟨site, world, kept, keep⟩, object⟩, held, locs, array, last, slots⟩, one, two, three,
    four, turn⟩ := h
  obtain ⟨⟨r0, r3, r4, r6, r7⟩, r10, r15, r16, r17, rd⟩ := regs
  rw [← mem] at world kept keep held locs one two three four turn
  exact ⟨⟨⟨⟨⟨pc, r4.trans site.top, fun _ _ => rfl, tls,
    (congrArg (·.getLsbD 0) rd).trans site.direction⟩, world, kept, keep⟩, r3.trans object⟩, held,
    locs, r6.trans array, r0.trans last, r10.trans slots⟩, r16.trans one, r17.trans two,
    r7.trans three, r15.trans four, turn⟩

/-- The search for the last place looks at four places. -/
theorem pickRound {o : Word} (h : Round p sp fs T I guard back base r P n 520#64 t)
    (round : o = 64#64 ∨ o = 80#64) (index : t.regs 1 = sp + o) :
    CheckedArrives p t (fun u =>
      (∃ j < 8, u.regs 2 = word j ∧ Round p sp fs T I guard back base r P n 541#64 u) ∨
      (o = 64#64 ∧ u.regs 1 = sp + 80#64 ∧
        Round p sp fs T I guard back base r P n 520#64 u)) := by
  have all := h
  obtain ⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, one, two, three, four, turn⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  cache_open h t as q f mem top kept df
  dsimp only at array last slots index
  have found {s : Nat → Word} {f : Flags} (value : ∃ j < 8, s 2 = word j) (regs : Same s q) :
      CheckedArrives p ⟨here + 541#64, s, f, mem, fs⟩ (fun u =>
        (∃ j < 8, u.regs 2 = word j ∧ Round p sp fs T I guard back base r P n 541#64 u) ∨
        (o = 64#64 ∧ u.regs 1 = sp + 80#64 ∧
          Round p sp fs T I guard back base r P n 520#64 u)) := by
    obtain ⟨j, few, eq⟩ := value
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨j, few, eq, all.same rfl rfl rfl regs⟩⟩
  have least (x : Word) : ∃ j < 8, ((x &&& 7#64).truncate 32).zeroExtend 64 = word j := by
    have flat : ((x &&& 7#64).truncate 32).zeroExtend 64 = x &&& 7#64 := by bv_decide
    refine ⟨(x &&& 7#64).toNat, ?_, flat.trans (by simp [word])⟩
    have : (x &&& 7#64) < 8 := by bv_decide
    exact this
  have load (k : Word) (few : k = 0#64 ∨ k = 4#64 ∨ k = 8#64 ∨ k = 12#64) :
      UserSpan p.readable (sp + (o + k)) 4 := by
    rcases round with rfl | rfl <;> rcases few with rfl | rfl | rfl | rfl <;>
      exact room.load _ 4 (by decide)
  have head : UserSpan p.readable (sp + o) 4 := by simpa using load 0#64 (.inl rfl)
  have same {s : Nat → Word} (e : ∀ j, j ≠ 1 → j ≠ 2 → s j = q j) : Same s q := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> exact e _ (by decide) (by decide)
  x86_loads code room [index] 541 520
  split
  · x86_loads code room [index] 541 520
    refine ⟨load _ (by simp), ?_⟩
    split
    · x86_block code 541 520
      exact found (least _) (same fun j _ b => by simp only [put_apply, b, ↓reduceIte])
    · x86_loads code room [index] 541 520
      refine ⟨load _ (by simp), ?_⟩
      split
      · x86_block code 541 520
        exact found (least _) (same fun j _ b => by simp only [put_apply, b, ↓reduceIte])
      · x86_loads code room [index] 541 520
        refine ⟨load _ (by simp), ?_⟩
        split
        · x86_block code 541 520
          exact found (least _) (same fun j _ b => by simp only [put_apply, b, ↓reduceIte])
        · x86_loads code room [index, last] 541 520
          rcases round with rfl | rfl
          · rw [ite_eq_right (by
              rw [beq_iff_eq]
              exact fun eq => absurd ((BitVec.add_right_inj _).mp eq) (by decide))]
            exact ⟨by dsimp only; decide, _, .refl, .inr ⟨rfl, rfl, all.same rfl rfl rfl
              (same fun j a _ => by simp only [put_apply, a, ↓reduceIte])⟩⟩
          · rw [ite_eq_left (by rw [beq_iff_eq]; rfl)]
            x86_loads code room [last] 541 520
            refine ArrivesWith.mono (mode := some p) (found ⟨1, by decide, ?_⟩
              (same fun j a b => by simp only [put_apply, a, b, ↓reduceIte])) fun _ done =>
                done.imp_right fun no => absurd no.1 (by decide)
            rfl
  · x86_block code 541 520
    exact found (least _) (same fun j a b => by simp only [put_apply, a, b, ↓reduceIte])

/-- The code chooses one of the places of the entry. -/
theorem pick (h : Round p sp fs T I guard back base r P n 475#64 t) :
    CheckedArrives p t (fun u => ∃ j < 8, u.regs 2 = word j ∧
      Round p sp fs T I guard back base r P n 541#64 u) := by
  have more : CheckedArrives p t (fun u => u.regs 1 = sp + 64#64 ∧
      Round p sp fs T I guard back base r P n 520#64 u) := by
    have all := h
    obtain ⟨⟨⟨h, object⟩, held, locs, array, last, slots⟩, one, two, three, four, turn⟩ := h
    obtain ⟨code, ex⟩ := h.text .insert rfl rfl
    cache_open h t as q f mem top kept df
    x86_block code 520
    exact ⟨by dsimp only; decide, _, .refl, array, all.same rfl rfl rfl
      ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨low, u, path, index, go⟩ := more
  obtain ⟨-, v, path2, found | ⟨-, index, go⟩⟩ := pickRound go (.inl rfl) index
  · exact ⟨low, v, path.trans path2, found⟩
  obtain ⟨-, w, path3, found | ⟨no, -⟩⟩ := pickRound go (.inr rfl) index
  · exact ⟨low, w, (path.trans path2).trans path3, found⟩
  · exact absurd no (by decide)

end BtcLean.Impl.ISA.X86.CacheInsert
