import BtcLean.Impl.ISA.RV64.CacheInsertAge
import BtcLean.Impl.ISA.RV64.CacheInsertLoop
import BtcLean.Impl.ISA.RV64.CacheInsertPlacesEnd
import BtcLean.Impl.ISA.RV64.CacheInsertReturn

/-!
  # The insertion into Core's signature cache on RV64

  This is the proof about the machine code of CuckooCache::cache::insert.

  Checked claims:
  * The function returns to its caller. It changes its stack block, the entry
    that the caller passed and the table.
  * If every entry of the table and the new entry meet a condition, then every
    entry of the table meets it afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open CoreSha (Service)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open Eval.WitnessHash (codeAway saved_all)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base m : Memory} {r f : Nat → Word} {t : State} {lib : Library} {post : State → Prop}
  {P : List UInt8 → Prop} {k i : Nat}

/-- The loop starts if a move is allowed. -/
theorem first (h : At p sp T I cell guard base r (live r f T sp cell) 506#64 t)
    (held : Held T P sp t.mem) (fixed : Fixed sp f) (slots : f 24 = T.slots) :
    CheckedArrives p t (fun u => ∃ f, Held T P sp u.mem ∧
      ((0 < T.depth.toNat ∧ Fixed sp f ∧ f 24 = T.slots ∧
        readLE u.mem (sp + 48#64) 8 = word 0 ∧
        At p sp T I cell guard base r (live r f T sp cell) 520#64 u) ∨
      At p sp T I cell guard base r (live r f T sp cell) 1232#64 u)) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  have depthAt := h.world.fields.depthAt
  have load := h.world.load 296#64 1 (by decide) (by decide)
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace depthAt : readLE mem (T.place + 296#64) 1 = T.depth := depthAt
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have field : q 9 + 88 = T.place + 296#64 := by rw [r9, BitVec.add_assoc]; rfl
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4)
      (e9 : s 9 = q 9) (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  have done : Changes (spots sp [(48#64, 8)]) mem mem := .refl
  rv_window code ex
  simp only [field, depthAt, top]
  refine ⟨load, ?_⟩
  refine Env.hold (J := fun m => readLE m (sp + 48#64) 8 = word 0) env done (by decide) (by decide)
    (Scan.read_eight ..) fun heap done turn => ?_
  have held2 := held.after (qs := []) h.world (by simpa using done) (by decide) (by simp)
    (by decide) (by decide) (by decide)
  have code : Mapped here coreRV64CuckooInsert heap := (Env.within env done (by decide)).text.1
  rv_window code ex
  simp only [beq_iff_eq]
  by_cases none : T.depth = 0
  · rw [ite_eq_left none]
    exact arriveSelf ⟨held2, .inr (keepH.write (fun _ mem => mem)
      ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ done (by decide))⟩
  · rw [ite_eq_right none]
    have some : 0 < T.depth.toNat := by
      rcases Nat.eq_zero_or_pos T.depth.toNat with zero | pos
      · exact absurd (BitVec.eq_of_toNat_eq zero) none
      · exact pos
    exact arriveSelf ⟨held2, .inl ⟨some, ⟨(kept 18 (by decide)).trans fixed.1,
      (kept 21 (by decide)).trans fixed.2.1, (kept 27 (by decide)).trans fixed.2.2⟩,
      (kept 24 (by decide)).trans slots, turn, keepH.write (fun _ mem => mem)
        ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ done (by decide)⟩⟩

/-- `CuckooCache::cache::insert` returns to its caller. If the entries of the
table and the new entry meet the condition, then all entries meet it after the
insertion. -/
theorem insert (srv : Serves lib p T I) (w : World p frame.zone sp T I cell guard m)
    (top : r 2 = sp + 320#64) (place : r 10 = T.place + 208#64) (new : r 11 = sp + 320#64)
    (even : r 1 &&& ~~~1 = r 1) (sound : T.Sound P m) (ok : P (argument m (sp + 320#64) 32#64))
    (next : ∀ u, CallSite (sp + 320#64) r (r 1) u →
      Changes (spots sp [frame.zone] ++ T.moving) m u.mem → T.Sound P u.mem →
      Served p lib post u) : Served p lib post ⟨here, r, m⟩ := by
  have byte : T.depth.toNat < 256 := by
    rw [← w.fields.depthAt]
    exact Core.read_byte _ _
  have last (u : State) (f : Nat → Word)
      (h : At p sp T I cell guard m r (live r f T sp cell) 1232#64 u) (held : Held T P sp u.mem) :
      Served p lib post u := by
    obtain ⟨v, path, site, mem⟩ := leave h even
    exact .code path (next v site (mem ▸ h.mem) (mem ▸ held.sound))
  obtain ⟨t, path, object, pt⟩ := enter w top place new
  have start : At p sp T I cell guard m r (live r r T sp cell) 48#64 t :=
    Body.start (F := frame) w pt (framed_changes m sp guard r) (by decide)
      (framed_kept m sp guard r)
  have framed : Changes (spots sp [(200#64, 120)] ++ []) m t.mem := by
    simpa [funext fun x => pt.mem x (by simp [Outside])] using framed_changes m sp guard r
  have sound1 := sound.after w.layout framed (clearSlots w (by decide) (by simp))
  have ok1 : P (argument t.mem (sp + 320#64) 32#64) := by
    rw [framed.argument (len := 32#64) (clearFrame w _ _ (by simp) (by decide) (by decide))]
    exact ok
  refine .code path (ageTable srv start object fun u h keep => ?_)
  have sub : ∀ q ∈ CacheAging.touched T, q ∈ side T := by simp [CacheAging.touched, side]
  have sound2 := sound1.after w.layout keep (clearSlots start.world (by decide) sub)
  have ok2 : P (argument u.mem (sp + 320#64) 32#64) := by
    rw [keep.argument (len := 32#64)
      (clearFrame start.world _ _ CacheAging.touched_moving (by decide) (by decide))]
    exact ok1
  have before := h.world
  obtain ⟨v, path2, keep, filled, f, r18, r21, r22, slots, r27, h⟩ := places h
  replace keep : Changes (spots sp [(0#64, 168)] ++ []) u.mem v.mem := by simpa using keep
  have held : Held T P sp v.mem := by
    refine ⟨filled.1, filled.2,
      sound2.after w.layout keep (clearSlots before (by decide) (by simp)), ?_⟩
    rw [keep.argument (len := 32#64) (clearFrame before _ _ (by simp) (by decide) (by decide))]
    exact ok2
  refine .code path2 (scanAll srv last (fun x f fixed slots h held => ?_) 7 0 (by decide) h held
    ⟨r18, r21, r27⟩ slots (by simpa [word] using r22))
  obtain ⟨y, path, g, held, ⟨pos, fixed, slots, turn, go⟩ | go⟩ := first h held fixed slots
  · exact .code path (loopAll srv byte last (T.depth.toNat - 1) 0 (by omega) go held fixed slots
      turn)
  · exact .code path (last y g go held)

end BtcLean.Impl.ISA.RV64.CacheInsert
