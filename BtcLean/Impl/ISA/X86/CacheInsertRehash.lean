import BtcLean.Impl.ISA.X86.CacheInsertHits

/-!
  # The end of a round of the insertion into Core's signature cache on x86-64

  Checked claims:
  * The code computes the places of the new current entry and counts the move.
  * The insertion goes on only while the number of moves is below the limit.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs scaled read_four)
open StackBlock (Within spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State} {P : List UInt8 → Prop} {n : Nat}

/-- The new places are in the frame. The next round starts if a move is
allowed. -/
theorem rehash (h : Ready p sp fs T I guard back base r P n t) (few : n + 1 < 256) :
    CheckedArrives p t (fun u =>
      (n + 1 < T.depth.toNat ∧ Round p sp fs T I guard back base r P (n + 1) 427#64 u) ∨
      Settled p sp fs T I guard back base r P 328#64 u) := by
  obtain ⟨⟨⟨h, object⟩, held⟩, copied, array, last, turn, ⟨s13, s12, s5, s8⟩, s11, s9, s14⟩ := h
  obtain ⟨code, ex⟩ := h.text .insert rfl rfl
  have room : StackRoom p 32 200 8 sp := h.world.room
  have sizeAt := h.world.fields.sizeAt
  have sizeLoad := (h.world.object 232#64 4 (by decide)).1
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have flat := Core.CacheIndex.flat small
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object held array last turn sizeAt s13 s12 s5 s8 s11 s9 s14
  have done : Changes (spots sp [(15#64, 1), (64#64, 32)]) mem mem := .refl
  have hits : Hits T.size sp (word n) [] mem := ⟨by simp, turn⟩
  x86_loads code room [top, object, sizeAt, flat]
  x86_hold room done code ex hits with [top, object] :=
    hits.push (k := 1) (by decide) (by decide) rfl (scaled small pos s13) small
  x86_hold room done code ex hits with [top, object] :=
    hits.push (k := 0) (by decide) (by decide) rfl (scaled small pos s14) small
  x86_hold room done code ex hits with [top, object] :=
    hits.push (k := 2) (by decide) (by decide) rfl (scaled small pos s12) small
  rw [hits.turn]
  refine ⟨⟨by stack_access room, by stack_access room⟩, (StackReads.hold room done code ex
    (by decide) (by decide) (hits.count (o := word (n + 1)) ?_) fun out done code hits => ?_).2⟩
  · have shape : word n + BitVec.zeroExtend 64 1#8 = word (n + 1) := by
      rw [word, word, BitVec.ofNat_add]; rfl
    have low : word (n + 1) < 256#64 := by
      change (word (n + 1)).toNat < 256
      rw [word, BitVec.toNat_ofNat]; omega
    rw [shape]
    bv_decide
  x86_loads code room [top, object, hits.turn]
  x86_hold room done code ex hits with [top, object, hits.turn] :=
    hits.push (k := 3) (by decide) (by decide) rfl (scaled small pos s5) small
  x86_hold room done code ex hits with [top, object] :=
    hits.push (k := 4) (by decide) (by decide) rfl (scaled small pos s8) small
  x86_hold room done code ex hits with [top, object] :=
    hits.push (k := 5) (by decide) (by decide) rfl (scaled small pos s11) small
  x86_hold room done code ex hits with [top, object] :=
    hits.push (k := 6) (by decide) (by decide) rfl (scaled small pos (by
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; omega)) small
  refine StackReads.hold room done code ex (by decide) (by decide)
    (hits.push (k := 7) (by decide) (by decide) rfl (scaled small pos s9) small)
    fun out done code hits => ?_
  have world := keepH.world.within done (by decide)
  have depthAt := world.fields.depthAt
  have depthLoad := (world.object 296#64 1 (by decide)).1
  x86_loads code room [top, object, depthAt]
  have slotsAt := world.fields.slotsAt
  have slotsLoad := (world.object 208#64 8 (by decide)).1
  have byte : T.depth.toNat < 256 := by
    rw [← depthAt]
    exact Core.read_byte _ _
  have order : (word (n + 1) <<< 56).toNat < (T.depth <<< 56).toNat ↔ n + 1 < T.depth.toNat := by
    have value : (word (n + 1)).toNat = n + 1 := by rw [word, BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, value, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have keep : Changes (spots sp [(15#64, 1), (64#64, 32)] ++ []) mem out := by simpa using done
  have held' := held.after keepH.world keep (by decide) (by simp) (by decide)
  have same (o : Word) (miss : ∀ r ∈ [((15#64, 1) : Word × Nat), (64#64, 32)], ∀ i : Fin 8,
      r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat) :
      readLE out (sp + o) 8 = readLE mem (sp + o) 8 :=
    done.read (StackBlock.clearSpot sp o 8 miss)
  simp only [order]
  by_cases more : n + 1 < T.depth.toNat
  · rw [ite_eq_right (by simpa using more)]
    x86_loads code room [top, object, slotsAt] 427
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨more, ⟨⟨⟨keepH.write (fun _ mem => mem)
      ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide), object⟩, held', hits.all (by decide),
      array, last, rfl⟩, copied.first.trans (same _ (by decide)).symm,
      copied.second.trans (same _ (by decide)).symm, copied.third.trans (same _ (by decide)).symm,
      copied.fourth.trans (same _ (by decide)).symm, hits.turn⟩⟩⟩
  · rw [ite_eq_left (by simpa using more)]
    exact ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨keepH.write (fun _ mem => mem)
      ⟨rfl, top, fun _ _ => rfl, rfl, df⟩ done (by decide), object⟩, held'⟩⟩

end BtcLean.Impl.ISA.X86.CacheInsert
