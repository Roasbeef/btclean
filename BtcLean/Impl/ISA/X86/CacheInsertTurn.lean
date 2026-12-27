import BtcLean.Impl.ISA.X86.CacheInsertReady
import BtcLean.Impl.ISA.X86.CacheInsertTurning

/-!
  # The old entry becomes the current entry of the insertion on x86-64

  After the swap the code exchanges the ages and stores the old entry in the
  frame.

  Checked claims:
  * The frame has the old entry, which meets the condition of the cache.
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
  {base : Memory} {r : Nat → Word} {t u : State} {P : List UInt8 → Prop} {n i : Nat}
  {w0 w1 w2 w3 off next : Word}

/-- Both results of a conditional move lead on. -/
theorem either {c : Prop} [Decidable c] {a b : State} {post : State → Prop}
    (yes : CheckedArrives p a post) (no : CheckedArrives p b post) :
    match (if c then some a else some b) with
    | some s => CheckedArrives p s post
    | none => False := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes
  · rw [ite_eq_right h]; exact no

/-- The parts of the frame that the code uses for the exchange. -/
abbrev work : List (Word × Nat) := [(16#64, 48), (96#64, 32)]

/-- Writes to the frame keep the entries of the table and the number of moves. -/
theorem workSound {m heap : Memory} (w : World p frame.zone sp fs T I guard m)
    (keep : Changes (spots sp work) m heap) (sound : T.Sound P m)
    (turn : readLE m (sp + 15#64) 1 = word n) :
    T.Sound P heap ∧ readLE heap (sp + 15#64) 1 = word n :=
  ⟨sound.after w.layout (rs := spots sp work ++ []) (by simpa using keep)
    (clearSlots w (by decide) (by simp)),
    (keep.read (StackBlock.clearSpot sp 15#64 1 (by decide))).trans turn⟩

/-- The code loads the words of the old entry into registers. -/
theorem turnStart (h : Swapped p sp fs T I guard back base r P n i t) :
    CheckedArrives p t (Turning p sp fs T I guard back base r P n i
      (t.regs 12) (t.regs 13) (t.regs 8) (t.regs 9) 645#64) := by
  obtain ⟨⟨⟨h, object⟩, held⟩, inside, index, row, words, array, last, turn⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have small := h.world.layout.small
  have ages := h.world.fields.epochsAt
  have age := (h.world.epoch inside).1
  have load := (h.world.object 248#64 8 (by decide)).1
  have even : (sp + 16#64).toNat % 16 = 0 := by
    have := h.world.aligned
    rw [BitVec.toNat_add]
    change (sp.toNat + 16) % 2 ^ 64 % 16 = 0
    omega
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held index row words array last turn ages
  have place : (word i).sshiftRight 6 <<< 3 = word (8 * (i / 64)) :=
    Core.CacheIndex.signed (inside.trans small)
  x86_walk code ex room [top, object, index, row, ages, place] 645
  refine ⟨⟨even, room.load 16#64 16 (by decide)⟩, ?_⟩
  rw [ite_eq_left even]
  change CheckedArrives p _ _
  have done : Changes (spots sp work) mem (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 mem
      (sp + 56#64) (q 9)) (sp + 120#64) (q 9)) (sp + 16#64) (q 12)) (sp + 24#64) (q 13)) := by
    spot_changes
  obtain ⟨sound, turn⟩ := workSound keepH.world done held.sound turn
  refine ⟨by dsimp only; decide, _, .refl, ⟨keepH.write (fun _ mem => mem)
    ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide), object⟩, sound, array, last, turn, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  stack_reads

/-- The code stores the first two words. -/
theorem turnPair (h : Turning p sp fs T I guard back base r P n i w0 w1 w2 w3 645#64 t) :
    CheckedArrives p t (fun u =>
      Turning p sp fs T I guard back base r P n i w0 w1 w2 w3 692#64 u ∧
        readLE u.mem (sp + 32#64) 8 = w0 ∧ readLE u.mem (sp + 40#64) 8 = w1 ∧
        (u.regs 9).toNat < 2 ^ 32) := by
  obtain ⟨⟨h, object⟩, sound, array, last, turn, age, one, two, three, four, stay⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object sound array last turn age one two three four stay
  x86_walk code ex room [top, one, two] 692
  have done : Changes (spots sp work) mem (storeLE 8 (storeLE 8 (storeLE 1 (storeLE 8 (storeLE 8
      mem (sp + 96#64) (q 12)) (sp + 104#64) (q 13)) (sp + 16#64)
        (if (!q 9 &&& q 1 == 0#64) = true then 1#64 else 0#64)) (sp + 32#64) w0) (sp + 40#64)
          w1) := by
    spot_changes
  obtain ⟨sound, turn⟩ := workSound keepH.world done sound turn
  have short (x : Word) : ((x.truncate 32).zeroExtend 64 : Word).toNat < 2 ^ 32 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  refine either ?_ ?_ <;>
    · refine ⟨by dsimp only; decide, _, .refl, ⟨⟨keepH.write (fun _ mem => mem)
        ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide), object⟩, sound, array, last, turn,
        age, one, two, three, four, ?_⟩, ?_, ?_, short _⟩ <;> stack_reads
      exact stay

/-- The code stores the third word and the ages. It loads the parts of the
words for the new places. -/
theorem turnLast (h : Turning p sp fs T I guard back base r P n i w0 w1 w2 w3 692#64 t)
    (lt : i < T.size) (words : Words P w0 w1 w2 w3) (low : readLE t.mem (sp + 32#64) 8 = w0)
    (high : readLE t.mem (sp + 40#64) 8 = w1) (ninth : (t.regs 9).toNat < 2 ^ 32) :
    CheckedArrives p t (Ready p sp fs T I guard back base r P n) := by
  obtain ⟨⟨h, object⟩, sound, array, last, turn, age, one, two, three, four, stay⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have write := (h.world.epoch lt).2
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object sound array last turn age one two three four stay low high ninth
  x86_steps 3 code ex room [top, age, three]
  have done : Changes (spots sp work) mem (storeLE 8 (storeLE 8 mem (sp + 48#64) w2)
      (sp + 112#64) (q 8)) := by
    spot_changes
  have reads (o : Word) (fit : (o - frame.zone.1).toNat + 8 ≤ frame.zone.2) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8))
        (T.epochs + word (8 * (i / 64))) (q 1)) (sp + o) 8 =
      readLE (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8)) (sp + o) 8 := by
    have clear := clearFrame (os := []) (qs := [T.epochRange]) keepH.world o 8
      (by simp [CacheTable.moving]) fit (by simp)
    refine (storeLE_changes.parts fun x mem => ?_).read clear
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨T.epochRange, by simp, CacheTable.epoch_part keepH.world.layout lt⟩
  have short (x : Word) : ((x.truncate 32).zeroExtend 64 : Word).toNat < 2 ^ 32 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  have r0 : readLE (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8)) (sp + 32#64) 8 =
      w0 := by stack_reads; exact low
  have r1 : readLE (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8)) (sp + 40#64) 8 =
      w1 := by stack_reads; exact high
  have r2 : readLE (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8)) (sp + 48#64) 8 =
      w2 := by stack_reads
  have r3 : readLE (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8)) (sp + 56#64) 8 =
      w3 := by stack_reads; exact stay
  obtain ⟨sound, turn⟩ := workSound keepH.world done sound turn
  have entry : P (argument (storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8))
      (sp + 32#64) 32#64) := by
    obtain ⟨m, a, ok, e0, e1, e2, e3⟩ := words
    rw [entryWords (heap := m) (b := a) (r0.trans e0)
      (by rw [BitVec.add_assoc]; exact r1.trans e1) (by rw [BitVec.add_assoc]; exact r2.trans e2)
      (by rw [BitVec.add_assoc]; exact r3.trans e3)]
    exact ok
  have half : Settled p sp fs T I guard back base r P 732#64
      ⟨here + 732#64, q, f, storeLE 8 (storeLE 8 mem (sp + 48#64) w2) (sp + 112#64) (q 8), fs⟩ :=
    ⟨⟨keepH.write (fun _ mem => mem) ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide),
      object⟩, sound, entry⟩
  exact ⟨by dsimp only; decide, _, .refl, half.side ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ object
    storeLE_changes (epoch_side keepH.world.layout lt),
    ⟨one.trans ((reads _ (by decide)).trans r0).symm,
      two.trans ((reads _ (by decide)).trans r1).symm,
      three.trans ((reads _ (by decide)).trans r2).symm,
      four.trans ((reads _ (by decide)).trans r3).symm⟩, array, last,
    ((storeLE_changes.parts (qs := spots sp [] ++ [T.epochRange]) fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨T.epochRange, by simp, CacheTable.epoch_part keepH.world.layout lt⟩).read
        (clearFrame keepH.world 15#64 1 (by simp [CacheTable.moving]) (by decide)
          (by simp))).trans turn,
    ⟨short _, short _, short _, short _⟩, short _, ninth, short _⟩

/-- All three steps. -/
theorem turnOver (h : Swapped p sp fs T I guard back base r P n i t) :
    CheckedArrives p t (Ready p sp fs T I guard back base r P n) := by
  obtain ⟨user, u, path, one⟩ := turnStart h
  obtain ⟨-, v, path2, two, low, high, ninth⟩ := turnPair one
  obtain ⟨-, w, path3, done⟩ := turnLast two h.inside h.words low high ninth
  exact ⟨user, w, (path.trans path2).trans path3, done⟩

end BtcLean.Impl.ISA.X86.CacheInsert
