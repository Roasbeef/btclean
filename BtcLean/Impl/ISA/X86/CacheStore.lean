import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.CacheInsert
import BtcLean.Impl.ISA.X86.CacheStoreEnter

/-!
  # A new entry in Core's signature cache on x86-64

  This is the proof about the machine code of SignatureCache::Set.

  Checked claims:
  * The function returns to its caller. It changes its stack block and the
    table.
  * If every entry of the table and the new entry meet a condition, then every
    entry of the table meets it afterwards.
-/

namespace BtcLean.Impl.ISA.X86.CacheStore

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CacheTables
open Core (CacheImports CacheTable)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base m : Memory} {r : Nat → Word} {f : Flags} {t : State} {lib : Library}
  {post : State → Prop} {P : List UInt8 → Prop}

/-- The code copies the entry to the stack and calls the insertion. -/
theorem insertSite (h : At p sp fs T I guard back base r (live r T I) 68#64 t)
    (entry : UserSpan p.readable (r 6) 32) (gap : StackBlock.Away frame.zone sp (r 6) 32) :
    CheckedArrives p t (fun u => ∃ q f heap,
      u = ⟨CacheInsert.here, q, f, storeLE 8 heap (sp + 18446744073709551576#64) (here + 103#64),
        fs⟩ ∧ q 4 = sp + 18446744073709551576#64 ∧ q 7 = T.place + 208#64 ∧
      (∀ j ∈ calleeSaved, q j = live r T I j) ∧ (q dfSlot).getLsbD 0 = false ∧
      Changes (spots sp [(18446744073709551584#64, 32)]) t.mem heap ∧
      argument heap (sp + 18446744073709551584#64) 32#64 = argument t.mem (r 6) 32#64) := by
  obtain ⟨code, ex⟩ := h.text .set rfl rfl
  have room : StackRoom p 4104 56 8 sp := h.world.room
  cache_open h t as q f mem top kept df
  have r3 : q 3 = T.place := kept 3 (by decide)
  have r5 : q 5 = r 6 := kept 5 (by decide)
  have e0 : UserSpan p.readable (r 6) 16 := by simpa using entry.field 0 16 (by decide)
  have e1 : UserSpan p.readable (r 6 + 16#64) 16 := entry.field 16 16 (by decide)
  have far : DisjointRead (sp - BitVec.ofNat 64 4104) 4168 (r 6) 32 := reads gap
  have g2 : DisjointRead (sp - BitVec.ofNat 64 4104) 4168 (r 6 + 16#64) 8 :=
    far.field 16 8 (by decide)
  have g3 : DisjointRead (sp - BitVec.ofNat 64 4104) 4168 (r 6 + 24#64) 8 :=
    far.field 24 8 (by decide)
  x86_walk code ex room [top, r3, r5, StackReads.foreign g2, StackReads.foreign g3]
  refine ⟨by dsimp only; decide, _, .refl, _, _, _, rfl, rfl, rfl, ?_, df, ?_, ?_⟩
  · cache_kept kept with []
  · spot_changes
  · refine CacheInsert.entryWords ?_ ?_ ?_ ?_ <;>
      · try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        stack_reads

/-- The stack guard is intact. The function returns, or it goes on with the
code that releases the lock. The facts are those of the state after the
argument leaves the stack. -/
theorem leave {q : Nat → Word}
    (h : At p sp fs T I guard back base r (live r T I) 103#64 ⟨here + 103#64, put q 4 sp, f, m, fs⟩)
    (low : q 4 = sp + 18446744073709551584#64) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 103#64, q, f, m, fs⟩ (fun u => u.mem = m ∧
      (CallSite (sp + 64#64) fs r back u ∨
        Calling (sp + 64#64) fs r m CacheTableCode.unlock.base back u ∧
          u.regs 7 = T.lock.1 ∧ u.directionFlag = false)) := by
  obtain ⟨code, ex⟩ := h.text .set rfl rfl
  have room : StackRoom p 4104 56 8 sp := h.world.room
  have tls : UserSpan p.readable (fs + 40#64) 8 := h.world.guardCell.area.1
  have value : readLE m (fs + 40#64) 8 = guard := h.world.guardCell.at_
  have held := h.kept
  have kept := h.site.kept
  have df : (q dfSlot).getLsbD 0 = false := h.site.direction
  replace code : Mapped here coreAMD64SignatureCacheSet m := code
  replace ex : UserSpan p.executable here coreAMD64SignatureCacheSet.size := ex
  simp only [Slots, Frame.values, List.map_cons, List.map_nil, List.forall_mem_cons] at held
  obtain ⟨s8, s56, s24, s32, s40, s48, -⟩ := held
  have r12 : q 12 = I.threads := kept 12 (by decide)
  have r13 : q 13 = T.place + 304#64 := kept 13 (by decide)
  have fourteen : q 14 = r 14 := kept 14 (by decide)
  have fifteen : q 15 = r 15 := kept 15 (by decide)
  x86_loads code room [low, r12]
  split
  · x86_loads code room [s8, value]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_loads code room [low, s56, s24, s32, s40, s48]
    exact ⟨user, .inl ⟨rfl, rfl, calleeSaved_all.mpr ⟨rfl, rfl, rfl, rfl, fourteen, fifteen⟩, rfl,
      df⟩⟩
  · x86_loads code room [s8, value]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_loads code room [low, r13, s56, s24, s32, s40, s48]
    have at_ : sp + 64#64 - 8 = sp + 56#64 := by bv_decide
    refine ⟨by dsimp only; decide, _, .refl, rfl, .inr ⟨⟨rfl, rfl, ?_, at_.symm,
      calleeSaved_all.mpr ⟨rfl, rfl, rfl, rfl, fourteen, fifteen⟩⟩, rfl, df⟩⟩
    rw [at_]
    exact (store_same s56).symm

/-- `SignatureCache::Set` returns to its caller. If the entries of the table
and the new entry meet the condition, then all entries meet it afterwards. -/
theorem store (srv : Serves lib p T) (w : World p frame.zone sp fs T I guard m)
    (top : r 4 = sp + 56#64) (place : r 7 = T.place) (link : readLE m (sp + 56#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) (user : back.toNat < 2 ^ 47)
    (entry : UserSpan p.readable (r 6) 32) (gap : StackBlock.Away frame.zone sp (r 6) 32)
    (still : Clear [T.lock] (r 6) 32) (sound : T.Sound P m) (ok : P (argument m (r 6) 32#64))
    (next : ∀ u, CallSite (sp + 64#64) fs r back u →
      Changes (spots sp [frame.zone] ++ T.moving) m u.mem → T.Sound P u.mem →
      Served p lib post u) : Served p lib post ⟨here, r, f, m, fs⟩ := by
  have calm {t u : Memory} {os : List (Word × Nat)} {qs : List (Word × Nat)}
      (keep : Changes (spots sp os ++ qs) t u) (small : StackBlock.Within frame.zone os)
      (sub : ∀ q ∈ qs, q ∈ [T.lock]) (sound : T.Sound P t) (ok : P (argument t (r 6) 32#64)) :
      T.Sound P u ∧ P (argument u (r 6) 32#64) := by
    have slots : Clear (spots sp os ++ qs) T.slots (32 * T.size) := fun x mem =>
      (List.mem_append.mp mem).elim ((w.own T.slotRange (by simp)).2.2.clear small x)
        fun mem => w.layout.quietSlots x (by
          rw [List.mem_singleton.mp (sub x mem)]; simp [CacheTable.quiet])
    have gap : Clear (spots sp os ++ qs) (r 6) 32 := fun x mem =>
      (List.mem_append.mp mem).elim (gap.clear small x) fun mem => still x (sub x mem)
    refine ⟨sound.after w.layout keep slots, ?_⟩
    rw [keep.argument (len := 32#64) gap]
    exact ok
  have main (t : State) (h : At p sp fs T I guard back m r (live r T I) 68#64 t)
      (sound : T.Sound P t.mem) (ok : P (argument t.mem (r 6) 32#64)) :
      Served p lib post t := by
    obtain ⟨-, u, path, q, f, heap, rfl, top, place, kept, df, keep, copied⟩ :=
      insertSite h entry gap
    obtain ⟨s, shape⟩ : ∃ s, s = sp + 18446744073709551376#64 := ⟨_, rfl⟩
    have e200 : sp + 18446744073709551576#64 = s + 200#64 := by rw [shape]; bv_decide
    have e208 : sp + 18446744073709551584#64 = s + 208#64 := by rw [shape]; bv_decide
    have push : Changes (spots sp [(18446744073709551576#64, 40)]) t.mem
        (storeLE 8 heap (sp + 18446744073709551576#64) (here + 103#64)) :=
      (StackBlock.spots_cover keep (by decide)).trans
        (StackBlock.spotStore (r := (18446744073709551576#64, 40)) (by simp) (by decide) _ _)
    have w2 := (h.world.within push (by decide)).nested (y := CacheInsert.frame.zone)
      (d := 18446744073709551376#64) (by decide) (by decide)
    have sound2 := (calm (qs := []) (by simpa using push) (by decide) (by simp) sound ok).1
    have ok2 : P (argument (storeLE 8 heap (sp + 18446744073709551576#64) (here + 103#64))
        (sp + 18446744073709551584#64) 32#64) := by
      rw [(StackBlock.spotStore (sp := sp) (o := 18446744073709551576#64) (n := 8)
        (r := (18446744073709551576#64, 8)) (os := [(18446744073709551576#64, 8)]) (by simp)
        (by decide) heap (here + 103#64)).argument (len := 32#64)
          (StackBlock.clearSpot sp _ 32 (by decide)), copied]
      exact ok
    have read : UserSpan p.readable (sp + 18446744073709551584#64) 32 :=
      part h.world.read _ 32 (by decide)
    have back2 : readLE (storeLE 8 heap (sp + 18446744073709551576#64) (here + 103#64))
        (sp + 18446744073709551576#64) 8 = here + 103#64 := Scan.read_eight ..
    refine .code path ?_
    generalize storeLE 8 heap (sp + 18446744073709551576#64) (here + 103#64) = m2
      at push w2 sound2 ok2 back2 ⊢
    rw [← shape] at w2
    rw [e208] at ok2 read
    rw [e200] at back2 top
    obtain ⟨-, y, path2, site, keep2, sound3⟩ := CacheInsert.insert (f := f) w2 top place back2 df
      (by decide) read sound2 ok2
    refine .code path2 ?_
    obtain ⟨pc, q', f', m3, seg⟩ := y
    obtain ⟨at_, top3, kept3, tls, df3⟩ := site
    replace at_ : pc = here + 103#64 := at_
    replace tls : seg = fs := tls
    subst at_ tls
    replace top3 : q' 4 = s + 208#64 := top3
    rw [← e208] at top3
    replace keep2 : Changes (spots sp [(18446744073709547512#64, 4104)] ++ T.moving) m2 m3 := by
      refine keep2.parts fun x mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
        obtain rfl := List.mem_singleton.mp inside
        refine ⟨(sp + 18446744073709547512#64, 4104), by simp [spots], ?_⟩
        rw [shape, BitVec.add_assoc]
        exact .offsets (by decide)
      · exact ⟨x, List.mem_append_right _ mem, .refl⟩
    have total : Changes (spots sp [(18446744073709547512#64, 4104)] ++ T.moving) t.mem m3 :=
      ((StackBlock.spots_cover push (by decide)).mono fun _ mem =>
        List.mem_append_left _ mem).trans keep2
    have h3 := h.next (u := ⟨here + 103#64, put q' 4 sp, f', m3, seg⟩) (off' := 103#64)
      (g' := live r T I) (fun _ mem => mem) ⟨rfl, rfl, fun j mem => ?_, rfl, df3⟩ total
      (by decide) (fun _ mem => mem)
    · obtain ⟨-, z, path3, same, site | ⟨call, lock, df⟩⟩ := leave h3 top3 user
      · exact .code path3 (next z site (same ▸ h3.mem) (same ▸ sound3))
      have outer := h3.world.nested (d := 64#64) (y := low) (by decide) (by decide)
      refine .code path3 (outer.locking srv (by decide) (by simp) call df user lock
        fun z' site keep _ => ?_)
      replace keep : Changes (spots sp [(18446744073709547576#64, 4104)] ++ [T.lock]) m3
          z'.mem := by
        refine keep.parts fun x mem => ?_
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
          obtain rfl := List.mem_singleton.mp inside
          refine ⟨(sp + 18446744073709547576#64, 4104), by simp [spots], ?_⟩
          rw [BitVec.add_assoc]
          exact .offsets (by decide)
        · exact ⟨x, List.mem_append_right _ mem, .refl⟩
      have slots : Clear (spots sp [(18446744073709547576#64, 4104)] ++ [T.lock]) T.slots
          (32 * T.size) := fun x mem =>
        (List.mem_append.mp mem).elim ((w.own T.slotRange (by simp)).2.2.clear (by decide) x)
          fun mem => w.layout.quietSlots x (by
            rw [List.mem_singleton.mp mem]; simp [CacheTable.quiet])
      refine next z' site (h3.mem.trans (keep.parts fun x mem => ?_))
        (sound3.after w.layout keep slots)
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
        obtain rfl := List.mem_singleton.mp inside
        exact ⟨(sp + frame.zone.1, frame.zone.2), by simp [spots], .offsets (by decide)⟩
      · exact ⟨x, List.mem_append_right _ (by
          rw [List.mem_singleton.mp mem]; simp [CacheTable.moving]), .refl⟩
    · refine (?_ : put q' 4 sp j = q j).trans (kept j mem)
      rw [← kept3 j mem]
      have : j ≠ 4 := fun eq => by subst eq; exact absurd mem (by decide)
      simp [put_apply, this]
  obtain ⟨-, t, path, ⟨-, keep, h⟩ | ⟨-, keep, h⟩⟩ := enter (f := f) w top place link df
  · obtain ⟨sound, ok⟩ := calm (qs := []) (by simpa using keep) (by decide) (by simp) sound ok
    exact .code path (main t h sound ok)
  · obtain ⟨sound, ok⟩ := calm (qs := []) (by simpa using keep) (by decide) (by simp) sound ok
    refine .code path (lock srv h fun u h keep => ?_)
    obtain ⟨sound, ok⟩ := calm keep (by decide) (by simp) sound ok
    exact main u h sound ok

end BtcLean.Impl.ISA.X86.CacheStore
