import BtcLean.Impl.ISA.QuadEqual
import BtcLean.Impl.ISA.X86.CacheLookupPlaces

/-!
  # The comparisons of a lookup in Core's signature cache on x86-64

  SignatureCache::Get compares the entry with the eight places, word by word.
  When it finds the entry it may mark the place.

  Checked claims:
  * The result is one only if the table has the entry.
  * The comparisons and the mark change no entry.
-/

namespace BtcLean.Impl.ISA.X86.CacheLookup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open Hasher (user)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {k : Nat}

/-- The code is at an offset of comparison `k`. RSI addresses its place. -/
structure Scan (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (off : Word) (k : Nat) (t : State) :
    Prop where
  /-- The point in the code. -/
  at_ : At p sp fs T I guard back base r (live r T I) off t
  /-- The array of places. -/
  locs : Locs T.size sp 8 t.mem
  /-- The current place. -/
  place : t.regs 6 = sp + word (4 * k)
  /-- The array of entries. -/
  slots : t.regs 8 = T.slots
  /-- The end of the array of places. -/
  last : t.regs 9 = sp + 32#64

/-- The live registers behind the comparisons. R12 is the result. -/
def found (g : Nat → Word) (T : CacheTable) (I : CacheImports) (b : Word) : Nat → Word :=
  fun j => if j = 12 then b else live g T I j

/-- After a different entry the code goes to the next place or ends the search. -/
theorem miss (h : Scan p sp fs T I guard back base r 368#64 k t) (lt : k < 8) :
    CheckedArrives p t (fun u =>
      (k + 1 < 8 ∧ Scan p sp fs T I guard back base r 256#64 (k + 1) u) ∨
      At p sp fs T I guard back base r (found r T I 0) 320#64 u) := by
  obtain ⟨at_, locs, place, slots, last⟩ := h
  obtain ⟨code, ex⟩ := at_.text .get rfl rfl
  have keepH := at_
  cache_open at_ t as q f mem top kept df
  replace place : q 6 = sp + word (4 * k) := place
  replace last : q 9 = sp + 32#64 := last
  have up : sp + (word (4 * k) + 4#64) = sp + word (4 * (k + 1)) := by
    rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
  have ends (j : Nat) (few : j < 8) : sp + 32#64 ≠ sp + word (4 * j) := fun eq =>
    (by decide : ∀ j < 8, 32#64 ≠ word (4 * j)) j few ((BitVec.add_right_inj _).mp eq)
  x86_block code
  x86_norm [place, last, up]
  by_cases more : k + 1 < 8
  · rw [ite_eq_left (by simpa using ends _ more)]
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, { keepH with
      site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, locs, rfl, slots, last⟩⟩
  · have eight : k + 1 = 8 := by omega
    rw [ite_eq_right (by rw [eight]; simp [word])]
    x86_block code
    exact ⟨by dsimp only; decide, _, .refl, .inr { keepH with
      site := ⟨rfl, top, by cache_kept kept with [found], rfl, df⟩ }⟩

/-- One comparison goes to the next place or ends the search. If it ends with
the result one, the table has the entry. -/
theorem compare (h : Scan p sp fs T I guard back base r 256#64 k t) (lt : k < 8)
    (entry : UserSpan p.readable (r 6) 32) :
    CheckedArrives p t (fun u =>
      (k + 1 < 8 ∧ Scan p sp fs T I guard back base r 256#64 (k + 1) u) ∨
      At p sp fs T I guard back base r (found r T I 0) 320#64 u ∨
      (T.Contains t.mem (argument t.mem (r 6) 32#64) ∧
        At p sp fs T I guard back base r (found r T I 1) 320#64 u)) := by
  obtain ⟨at_, locs, place, slots, last⟩ := h
  have inside := locs k lt
  obtain ⟨code, ex⟩ := at_.text .get rfl rfl
  have room : StackRoom p 4104 88 8 sp := at_.world.room
  have load : UserSpan p.readable (sp + word (4 * k)) 4 := room.load (word (4 * k)) 4
    ((by decide : ∀ k < 8, (word (4 * k) + BitVec.ofNat 64 4104).toNat + 4 ≤ 4104 + 88 + 8) k lt)
  obtain ⟨v, value⟩ : ∃ v, readLE t.mem (sp + word (4 * k)) 4 = v := ⟨_, rfl⟩
  rw [value] at inside
  have small := inside.trans at_.world.layout.small
  have slot := (at_.world.slot inside).1
  have mark := at_.world.mark inside
  have marksAt := at_.world.fields.marksAt
  have marksLoad := (at_.world.object 240#64 8 (by decide)).1
  have leave {u : State} (go : Scan p sp fs T I guard back base r 368#64 k u) :
      CheckedArrives p u (fun u => (k + 1 < 8 ∧ Scan p sp fs T I guard back base r 256#64 (k + 1) u)
        ∨ At p sp fs T I guard back base r (found r T I 0) 320#64 u ∨
          (T.Contains t.mem (argument t.mem (r 6) 32#64) ∧
            At p sp fs T I guard back base r (found r T I 1) 320#64 u)) :=
    ArrivesWith.mono (mode := some p) (miss go lt) fun _ done => done.imp_right .inl
  have keepH := at_
  cache_open at_ t as q f mem top kept df
  replace value : readLE mem (sp + word (4 * k)) 4 = v := value
  replace place : q 6 = sp + word (4 * k) := place
  replace slots : q 8 = T.slots := slots
  replace last : q 9 = sp + 32#64 := last
  replace marksAt : readLE mem (T.place + 240#64) 8 = T.marks := marksAt
  have r14 : q 14 = r 6 := kept 14 (by decide)
  obtain ⟨a, shape⟩ : ∃ a, T.slot v.toNat = a := ⟨_, rfl⟩
  have e0 : v <<< 5 + T.slots = a := by
    rw [Core.CacheIndex.times small, BitVec.add_comm]; exact shape
  have plus (o : Word) : v <<< 5 + (T.slots + o) = a + o := by rw [← BitVec.add_assoc, e0]
  rw [shape] at slot
  have piece (b : Word) (h : UserSpan p.readable b 32) (o : Nat) (le : o + 8 ≤ 32) :
      UserSpan p.readable (b + BitVec.ofNat 64 o) 8 := h.field o 8 le
  have a0 : UserSpan p.readable a 8 := by simpa using piece a slot 0 (by decide)
  have a1 := piece a slot 8 (by decide)
  have a2 := piece a slot 16 (by decide)
  have a3 := piece a slot 24 (by decide)
  have b0 : UserSpan p.readable (r 6) 8 := by simpa using piece _ entry 0 (by decide)
  have b1 := piece _ entry 8 (by decide)
  have b2 := piece _ entry 16 (by decide)
  have b3 := piece _ entry 24 (by decide)
  x86_loads code room [place, value, slots, r14, Core.CacheIndex.unsigned small, e0, plus]
  split
  · exact leave ⟨{ keepH with site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, locs,
      place, slots, last⟩
  x86_loads code room [r14]
  split
  · exact leave ⟨{ keepH with site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, locs,
      place, slots, last⟩
  next low high =>
  have has : T.Contains mem (argument mem (r 6) 32#64) := by
    refine ⟨v.toNat, inside, ?_⟩
    rw [shape]
    exact argument_xor (by simpa using low) (by simpa using high)
  x86_loads code room []
  split
  · have r12 : q 12 = T.place := kept 12 (by decide)
    x86_loads code room [r12, marksAt, Core.CacheIndex.unsigned small, Core.CacheIndex.byte]
    refine ⟨mark, (storeAway mark.2 code ex fun heap keep code => ?_).2⟩
    x86_block code
    x86_block code 320
    refine ⟨by dsimp only; decide, _, .refl, .inr (.inr ⟨has, ?_⟩)⟩
    refine keepH.next (os := []) (qs := [T.markRange]) quiet_moving
      ⟨rfl, top, by cache_kept kept with [found], rfl, df⟩ ?_ (by simp) (by simp)
    exact keep.parts fun x mem => ⟨T.markRange, by simp, by
      rw [List.mem_singleton.mp mem]
      exact CacheTable.mark_part keepH.world.layout inside⟩
  · x86_block code 320
    exact ⟨by dsimp only; decide, _, .refl, .inr (.inr ⟨has, { keepH with
      site := ⟨rfl, top, by cache_kept kept with [found], rfl, df⟩ }⟩)⟩

/-- The comparisons end with the result. If it is one, the table has the
entry. -/
theorem scanAll (n : Nat) (size : k + (n + 1) = 8)
    (h : Scan p sp fs T I guard back base r 256#64 k t)
    (entry : UserSpan p.readable (r 6) 32) (away : StackBlock.Away frame.zone sp (r 6) 32)
    (still : Clear T.quiet (r 6) 32) :
    CheckedArrives p t (fun u => ∃ b,
      (b = 0 ∨ b = 1 ∧ T.Contains base (argument base (r 6) 32#64)) ∧
      At p sp fs T I guard back base r (found r T I b) 320#64 u) := by
  have outer {k : Nat} {t : State} (g : Scan p sp fs T I guard back base r 256#64 k t)
      (has : T.Contains t.mem (argument t.mem (r 6) 32#64)) :
      T.Contains base (argument base (r 6) 32#64) := by
    have clear {a : Word} {n : Nat} (away : StackBlock.Away frame.zone sp a n)
        (quiet : Clear T.quiet a n) : Clear (spots sp [frame.zone] ++ T.quiet) a n := fun q mem =>
      (List.mem_append.mp mem).elim (away.clear (by decide) q) (quiet q)
    rw [g.at_.mem.argument (len := 32#64) (clear away still)] at has
    exact has.before g.at_.world.layout g.at_.mem
      (clear (g.at_.world.own T.slotRange (by simp)).2.2 g.at_.world.layout.quietSlots)
  induction n generalizing k t with
  | zero =>
    refine ArrivesWith.mono (mode := some p) (compare h (by omega) entry) fun u done => ?_
    rcases done with ⟨more, -⟩ | done | ⟨has, done⟩
    · omega
    · exact ⟨0, .inl rfl, done⟩
    · exact ⟨1, .inr ⟨rfl, outer h has⟩, done⟩
  | succ n ih =>
    obtain ⟨user, u, path, done⟩ := compare h (by omega) entry
    rcases done with ⟨more, go⟩ | done | ⟨has, done⟩
    · obtain ⟨-, v, rest, out⟩ := ih (by omega) go
      exact ⟨user, v, path.trans rest, out⟩
    · exact ⟨user, u, path, 0, .inl rfl, done⟩
    · exact ⟨user, u, path, 1, .inr ⟨rfl, outer h has⟩, done⟩

end BtcLean.Impl.ISA.X86.CacheLookup
