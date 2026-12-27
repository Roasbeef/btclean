import BtcLean.Impl.ISA.X86.CacheAgingEnter

/-!
  # The loop that counts new entries of Core's signature cache on x86-64

  Checked claims:
  * The loop reads the ages and the marks of all entries and changes nothing.
-/

namespace BtcLean.Impl.ISA.X86.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {i : Nat}

/-- The code is behind the first loop. -/
structure Counted (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (t : State) : Prop
    extends At p sp fs T I guard back base r 144#64 t where
  /-- The ages. -/
  ages : t.regs 8 = T.epochs
  /-- The number of entries. -/
  count : t.regs 9 = word T.size
  /-- The counter is zero. -/
  zero : t.regs 6 = 0

/-- The loop looks at one entry. -/
theorem countStep (h : Counting p sp fs T I guard back base r 88#64 i t) (lt : i < T.size) :
    CheckedArrives p t (fun u =>
      (i + 1 < T.size ∧ Counting p sp fs T I guard back base r 88#64 (i + 1) u) ∨
      Counted p sp fs T I guard back base r u) := by
  obtain ⟨⟨h, object⟩, index, ages, count, zero⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have small := h.world.layout.small
  have marks := h.world.fields.marksAt
  have age := (h.world.epoch lt).1
  have mark := (h.world.mark lt).1
  have load := (h.world.object 240#64 8 (by decide)).1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object index ages count zero marks
  have flat := Core.CacheIndex.flat (lt.trans small)
  have place : (word i).sshiftRight 6 <<< 3 = word (8 * (i / 64)) :=
    Core.CacheIndex.signed (lt.trans small)
  have up : ((word i + 1#64).truncate 32).zeroExtend 64 = word (i + 1) := by
    rw [show word i + 1#64 = word (i + 1) by rw [word, word, BitVec.ofNat_add]]
    exact Core.CacheIndex.flat (by omega)
  have far : (word (i + 1)).toNat = i + 1 := Core.CacheIndex.value (by omega)
  have last : (word T.size).toNat = T.size := Core.CacheIndex.value small
  have flat2 : ((word (i + 1)).truncate 32).zeroExtend 64 = word (i + 1) :=
    Core.CacheIndex.flat (by omega)
  have flat3 := Core.CacheIndex.flat small
  have byte : word i >>> 3 = word (i / 8) := by
    rw [Core.CacheIndex.byte, Core.CacheIndex.value (lt.trans small)]
  x86_loads code room [object, index, ages, flat, place]
  split
  · x86_loads code room [index, count, up, flat2, flat3, far, last]
    by_cases more : i + 1 < T.size
    · rw [ite_eq_right (by simpa using more)]
      exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, ⟨{ keepH with
        site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, rfl, ages, count,
        zero⟩⟩
    · rw [ite_eq_left (by simpa using more)]
      exact ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨{ keepH with
        site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, ages, count, zero⟩⟩
  · x86_loads code room [object, index, count, marks, flat, byte, up, flat2, flat3, far, last]
    simp only [decide_eq_true_eq]
    by_cases more : i + 1 < T.size
    · rw [ite_eq_left more]
      exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, ⟨{ keepH with
        site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, rfl, ages, count,
        zero⟩⟩
    · rw [ite_eq_right more]
      exact ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨{ keepH with
        site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, ages, count, zero⟩⟩

/-- The loop ends. -/
theorem countAll (n i : Nat) (left : i + (n + 1) = T.size)
    (h : Counting p sp fs T I guard back base r 88#64 i t) :
    CheckedArrives p t (Counted p sp fs T I guard back base r) := by
  induction n generalizing i t with
  | zero =>
    refine ArrivesWith.mono (mode := some p) (countStep h (by omega)) fun u done => ?_
    rcases done with ⟨more, -⟩ | done
    · omega
    · exact done
  | succ n ih =>
    obtain ⟨user, u, path, ⟨more, go⟩ | done⟩ := countStep h (by omega)
    · obtain ⟨-, v, rest, done⟩ := ih (i + 1) (by omega) go
      exact ⟨user, v, path.trans rest, done⟩
    · exact ⟨user, u, path, done⟩

end BtcLean.Impl.ISA.X86.CacheAging
