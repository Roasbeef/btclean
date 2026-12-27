import BtcLean.Impl.ISA.X86.CacheAgingCount

/-!
  # The loop that ages entries of Core's signature cache on x86-64

  Checked claims:
  * After the first loop the code sets the counter or starts the second loop.
  * The second loop changes only marks and ages.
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

/-- The code is at the head of the second loop with entry `i`. -/
structure Sweeping (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (i : Nat) (t : State) : Prop
    extends At p sp fs T I guard back base r 197#64 t where
  /-- The ages. -/
  ages : t.regs 8 = T.epochs
  /-- The index of the entry. -/
  index : t.regs 6 = word i

/-- With many entries of the newer generation the second loop starts. Otherwise
the function only sets the counter. -/
theorem choose (h : Counted p sp fs T I guard back base r t) :
    CheckedArrives p t (fun u => At p sp fs T I guard back base r 264#64 u ∨
      Sweeping p sp fs T I guard back base r 0 u) := by
  obtain ⟨⟨h, object⟩, ages, count, zero⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have load := (h.world.object 292#64 4 (by decide)).1
  have flat := Core.CacheIndex.flat small
  have some := Core.CacheIndex.positive small pos
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object count zero
  x86_loads code room [object]
  split
  · x86_block code 264
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨{ keepH with
      site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩⟩
  · x86_loads code room [count, flat]
    rw [ite_eq_right fun eq => some (beq_iff_eq.mp eq)]
    x86_loads code room [object] 197
    exact ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨{ keepH with
      site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, ages, zero⟩⟩

/-- The code compares the next index with the number of entries. -/
theorem sweepNext {off : Word} (h : At p sp fs T I guard back base r off t)
    (index : t.regs 6 = word (i + 1)) (lt : i < T.size) (place : off = 188#64 ∨ off = 256#64) :
    CheckedArrives p t (fun u =>
      (i + 1 < T.size ∧ Sweeping p sp fs T I guard back base r (i + 1) u) ∨
      At p sp fs T I guard back base r 261#64 u) := by
  obtain ⟨h, object⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have small := h.world.layout.small
  have size := h.world.fields.sizeAt
  have ages := h.world.fields.epochsAt
  have load := (h.world.object 232#64 4 (by decide)).1
  have load2 := (h.world.object 248#64 8 (by decide)).1
  have flat : ((word (i + 1)).truncate 32).zeroExtend 64 = word (i + 1) :=
    Core.CacheIndex.flat (by omega)
  have flat2 := Core.CacheIndex.flat small
  have far : (word (i + 1)).toNat = i + 1 := Core.CacheIndex.value (by omega)
  have last : (word T.size).toNat = T.size := Core.CacheIndex.value small
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object index size ages
  have again {f : Flags} : Sweeping p sp fs T I guard back base r (i + 1)
      ⟨here + 197#64, put q 8 T.epochs, f, mem, fs⟩ :=
    ⟨⟨{ keepH with site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, rfl, index⟩
  have done {f : Flags} : At p sp fs T I guard back base r 261#64
      ⟨here + 261#64, q, f, mem, fs⟩ :=
    ⟨{ keepH with site := ⟨rfl, top, kept, rfl, df⟩ }, object⟩
  rcases place with rfl | rfl
  · x86_loads code room [object, index, size, flat, flat2, far, last]
    by_cases more : i + 1 < T.size
    · rw [ite_eq_right (by simpa using more)]
      x86_loads code room [object, ages] 197
      exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, again⟩⟩
    · rw [ite_eq_left (by simpa using more)]
      exact ⟨by dsimp only; decide, _, .refl, .inr done⟩
  · x86_loads code room [object, index, size, flat, flat2, far, last]
    simp only [decide_eq_true_eq]
    by_cases more : i + 1 < T.size
    · rw [ite_eq_left more]
      x86_loads code room [object, ages] 197
      exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, again⟩⟩
    · rw [ite_eq_right more]
      exact ⟨by dsimp only; decide, _, .refl, .inr done⟩

/-- The loop handles one entry. -/
theorem sweepStep (h : Sweeping p sp fs T I guard back base r i t) (lt : i < T.size) :
    CheckedArrives p t (fun u =>
      (i + 1 < T.size ∧ Sweeping p sp fs T I guard back base r (i + 1) u) ∨
      At p sp fs T I guard back base r 261#64 u) := by
  obtain ⟨⟨h, object⟩, ages, index⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have small := h.world.layout.small
  have marks := h.world.fields.marksAt
  have age := h.world.epoch lt
  have mark := h.world.mark lt
  have load := (h.world.object 240#64 8 (by decide)).1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object index ages marks
  have flat := Core.CacheIndex.flat (lt.trans small)
  have up : ((word i + 1#64).truncate 32).zeroExtend 64 = word (i + 1) := by
    rw [show word i + 1#64 = word (i + 1) by rw [word, word, BitVec.ofNat_add]]
    exact Core.CacheIndex.flat (by omega)
  have byte : word i >>> 3 = word (i / 8) := by
    rw [Core.CacheIndex.byte, Core.CacheIndex.value (lt.trans small)]
  have flip := BitVec.add_comm (word (8 * (i / 64))) T.epochs
  x86_loads code room [index, ages, flat, Core.CacheIndex.masked (lt.trans small), flip]
  refine ⟨age.1, ?_⟩
  split
  · x86_loads code room [index]
    refine ⟨age.2, sweepNext (off := 188#64) ⟨keepH.next (os := []) (qs := [T.epochRange])
      touched_moving ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ ?_ (by simp) (by simp),
      object⟩ up lt (.inl rfl)⟩
    exact storeLE_changes.parts fun x mem => ⟨T.epochRange, by simp, by
      rw [List.mem_singleton.mp mem]
      exact CacheTable.epoch_part keepH.world.layout lt⟩
  · x86_loads code room [object, index, marks, flat, byte]
    refine ⟨mark, (storeAway mark.2 code ex fun heap keep code => ?_).2⟩
    x86_loads code room [index, up] 256
    refine sweepNext (off := 256#64) ⟨keepH.next (os := []) (qs := [T.markRange]) touched_moving
      ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ ?_ (by simp) (by simp), object⟩ rfl lt
      (.inr rfl)
    exact keep.parts fun x mem => ⟨T.markRange, by simp, by
      rw [List.mem_singleton.mp mem]
      exact CacheTable.mark_part keepH.world.layout lt⟩

/-- The loop ends. -/
theorem sweepAll (n i : Nat) (left : i + (n + 1) = T.size)
    (h : Sweeping p sp fs T I guard back base r i t) :
    CheckedArrives p t (At p sp fs T I guard back base r 261#64) := by
  induction n generalizing i t with
  | zero =>
    refine ArrivesWith.mono (mode := some p) (sweepStep h (by omega)) fun u done => ?_
    rcases done with ⟨more, -⟩ | done
    · omega
    · exact done
  | succ n ih =>
    obtain ⟨user, u, path, ⟨more, go⟩ | done⟩ := sweepStep h (by omega)
    · obtain ⟨-, v, rest, done⟩ := ih (i + 1) (by omega) go
      exact ⟨user, v, path.trans rest, done⟩
    · exact ⟨user, u, path, done⟩

end BtcLean.Impl.ISA.X86.CacheAging
