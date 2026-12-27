import BtcLean.Impl.ISA.RV64.CacheInsertFree
import BtcLean.Impl.ISA.RV64.CacheInsertMove
import BtcLean.Impl.ISA.RV64.CacheInsertRehashEnd
import BtcLean.Impl.ISA.RV64.CacheInsertStore
import BtcLean.Impl.ISA.RV64.CacheInsertWords

/-!
  # The loop of the insertion into Core's signature cache on RV64

  The code moves entries until one of them finds a free place or the greatest
  number of moves is reached.

  Checked claims:
  * The loop ends. Every entry of the table still meets the condition.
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
  {base : Memory} {r f : Nat → Word} {t : State} {lib : Library} {post : State → Prop}
  {P : List UInt8 → Prop} {k i : Nat}

/-- After a move the code goes on with the new current entry. -/
theorem continue_ (h : At p sp T I cell guard base r (live r f T sp cell) 680#64 t)
    (held : Held T P sp t.mem) (fixed : Fixed sp f) (lt : i < T.size) (index : f 23 = word i)
    {n : Nat} (turn : readLE t.mem (sp + 48#64) 8 = word n) (few : n + 1 < 256) :
    CheckedArrives p t (fun u => ∃ f, Held T P sp u.mem ∧
      readLE u.mem (sp + 48#64) 8 = word (n + 1) ∧
      ((n + 1 < T.depth.toNat ∧ Fixed sp f ∧ f 24 = T.slots ∧
        At p sp T I cell guard base r (live r f T sp cell) 520#64 u) ∨
      At p sp T I cell guard base r (live r f T sp cell) 1232#64 u)) := by
  obtain ⟨u, path, g, fixed, keep, target, h2⟩ := swapAge h lt index fixed
  have held2 := held.after (qs := []) h.world (by simpa using keep) (by decide) (by simp)
    (by decide) (by decide) (by decide)
  have turn2 := (keep.read (StackBlock.clearSpot sp 48#64 8 (by decide))).trans turn
  obtain ⟨v, path2, g, fixed, keep, size, s0, s1, s2, second, h3⟩ :=
    firstWords h2 lt fixed target held2.links
  have held3 := held2.after h2.world keep (by decide) (by simp) (by decide) (by decide)
    (by decide)
  have turn3 := (keep.read (clearFrame h2.world 48#64 8 (by simp [CacheTable.moving]) (by decide)
    (by decide))).trans turn2
  obtain ⟨w, path3, g, fixed, keep, part, size, third, s3, s4, s5, last, mask, h4⟩ :=
    rehashStart h3 fixed size s0 s1 s2 second turn3 held3.links
  obtain ⟨x, path4, g, fixed, keep2, locs, turn4, depth, count, h5⟩ :=
    rehashEnd h4 fixed part size third s3 s4 s5 last mask
  replace keep := keep.trans keep2
  have step : ((word n + 1).truncate 32).signExtend 64 &&& 255 = word (n + 1) :=
    (by decide +kernel : ∀ n < 255,
      ((word n + 1).truncate 32).signExtend 64 &&& 255 = word (n + 1)) n (by omega)
  rw [step] at turn4 count
  have held5 : Held T P sp x.mem := by
    refine ⟨locs, fun k few => ?_, ?_, ?_⟩
    · have clear : Clear (spots sp [(48#64, 120)]) (sp + 0#64) 48 :=
        StackBlock.clearSpot sp 0#64 48 (by decide)
      rw [BitVec.add_zero] at clear
      rw [keep.read (clear.field (8 * k) 8 (by omega))]
      exact held3.links k few
    · exact held3.sound.after h3.world.layout keep
        ((h3.world.own T.slotRange (by simp)).2.2.clear (by decide))
    · rw [keep.argument (len := 32#64) (StackBlock.clearSpot sp 320#64 32 (by decide))]
      exact held3.entry
  have env := h5.env (h5.world.linked .insert)
  have point := h5.point
  have keepH := h5
  have slotsAt := h5.world.fields.slotsAt
  have load := h5.world.load 208#64 8 (by decide) (by decide)
  have more : CheckedArrives p x (fun u => ∃ f, u.mem = x.mem ∧
      ((n + 1 < T.depth.toNat ∧ Fixed sp f ∧ f 24 = T.slots ∧
        At p sp T I cell guard base r (live r f T sp cell) 520#64 u) ∨
      At p sp T I cell guard base r (live r f T sp cell) 1232#64 u)) := by
    rv_tap_open point env x here coreRV64CuckooInsert as q mem top kept change code ex
    replace depth : q 16 = T.depth := depth
    replace count : q 30 = word (n + 1) := count
    replace slotsAt : readLE mem (T.place + 208#64) 8 = T.slots := slotsAt
    have value : (word (n + 1)).toNat = n + 1 := by
      rw [word, BitVec.toNat_ofNat]; omega
    have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
    have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4)
        (e9 : s 9 = q 9) (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
      live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
        (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
        (e20.trans (kept 20 (by decide)))
    rv_window code ex
    simp only [depth, count, value, decide_eq_true_eq]
    by_cases more : n + 1 < T.depth.toNat
    · rw [ite_eq_right (by omega)]
      rv_block code 520
      rw [r9, slotsAt, top]
      exact ⟨load, env.get (o := 56#64) (n := 8) (by decide), arriveSelf ⟨rfl, .inl ⟨more,
        ⟨(kept 18 (by decide)).trans fixed.1, (kept 21 (by decide)).trans fixed.2.1,
          (kept 27 (by decide)).trans fixed.2.2⟩, rfl,
        { keepH with pc := rfl, top := top, live := still _ rfl rfl rfl rfl rfl }⟩⟩⟩
    · rw [ite_eq_left (by omega)]
      exact arriveSelf ⟨rfl, .inr
        { keepH with pc := rfl, top := top, live := still _ rfl rfl rfl rfl rfl }⟩
  obtain ⟨y, path5, g, mem, done⟩ := more
  exact ⟨y, (((path.trans path2).trans path3).trans path4).trans path5, g, mem ▸ held5,
    mem ▸ turn4, done⟩

/-- The loop ends. -/
theorem loopAll (srv : Serves lib p T I) (small : T.depth.toNat < 256)
    (last : ∀ u f, At p sp T I cell guard base r (live r f T sp cell) 1232#64 u →
      Held T P sp u.mem → Served p lib post u) (fuel n : Nat)
    (size : n + (fuel + 1) = T.depth.toNat)
    (h : At p sp T I cell guard base r (live r f T sp cell) 520#64 t) (held : Held T P sp t.mem)
    (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (turn : readLE t.mem (sp + 48#64) 8 = word n) : Served p lib post t := by
  induction fuel generalizing n f t with
  | zero =>
    obtain ⟨u, path, g, mem, fixed, slots, ⟨i, lt, index, mark, go⟩ | go⟩ :=
      freeStart h held.locs fixed slots
    · exact .code path (store srv go (mem ▸ held) lt index mark slots last)
    refine .code path (move srv go (mem ▸ held) fixed slots (mem ▸ turn)
      fun v g i lt fixed _ index go held turn => ?_)
    obtain ⟨w, path, g, held, -, ⟨more, -⟩ | go⟩ :=
      continue_ go held fixed lt index turn (by omega)
    · omega
    · exact .code path (last w g go held)
  | succ fuel ih =>
    obtain ⟨u, path, g, mem, fixed, slots, ⟨i, lt, index, mark, go⟩ | go⟩ :=
      freeStart h held.locs fixed slots
    · exact .code path (store srv go (mem ▸ held) lt index mark slots last)
    refine .code path (move srv go (mem ▸ held) fixed slots (mem ▸ turn)
      fun v g i lt fixed _ index go held turn => ?_)
    obtain ⟨w, path, g, held, turn, ⟨-, fixed, slots, go⟩ | go⟩ :=
      continue_ go held fixed lt index turn (by omega)
    · exact .code path (ih (n + 1) (by omega) go held fixed slots turn)
    · exact .code path (last w g go held)

end BtcLean.Impl.ISA.RV64.CacheInsert
