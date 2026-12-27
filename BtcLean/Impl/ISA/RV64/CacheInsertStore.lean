import BtcLean.Impl.ISA.RV64.CacheInsertCopy
import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # The write to a free place of Core's signature cache on RV64

  The code copies the entry to a marked place, clears the mark and sets the
  age.

  Checked claims:
  * After the write every entry of the table meets the condition.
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

/-- The code passes a free place and the entry to memcpy. -/
theorem storeSite (h : At p sp T I cell guard base r (live r f T sp cell) 1150#64 t)
    (lt : i < T.size) (index : f 23 = word i) (mark : f 25 = word (i / 8))
    (slots : f 24 = T.slots) :
    CheckedArrives p t (fun u => ∃ f, f 18 = word i ∧ f 25 = word (i / 8) ∧
      Calling sp (live r f T sp cell) t.mem Service.copy.base (here + 1178#64) u ∧
      u.regs 10 = T.slot i ∧ u.regs 11 = sp + 320#64 ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have small := h.world.layout.small
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  have r8 : q 8 = sp + 320#64 := kept 8 (by decide)
  have r23 : q 23 = word i := (kept 23 (by decide)).trans index
  have r24 : q 24 = T.slots := (kept 24 (by decide)).trans slots
  have r25 : q 25 = word (i / 8) := (kept 25 (by decide)).trans mark
  have value : (word i).toNat = i := Core.CacheIndex.value (lt.trans small)
  have short : (word i).toNat < 2 ^ 31 := by rw [value]; exact lt.trans small
  have times := Core.CacheIndex.times short
  rw [value] at times
  rv_window code ex
  simp only [r23, r24, Core.CacheIndex.wide short, times]
  exact arriveSelf ⟨rfl, r25, ⟨rfl, rfl, rfl, top, live_self (kept 3 (by decide))
    (kept 4 (by decide)) r8 (kept 9 (by decide)) (kept 20 (by decide))⟩,
    BitVec.add_comm .., r8, rfl⟩

/-- The code passes the mark to the atomic operation. -/
theorem markSite (h : At p sp T I cell guard base r (live r f T sp cell) 1178#64 t)
    (mark : f 25 = word (i / 8)) : CheckedArrives p t (fun u =>
      Calling sp (live r f T sp cell) t.mem CacheTableCode.fetchAnd.base (here + 1206#64) u ∧
        u.regs 10 = T.marks + word (i / 8)) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have marks := h.world.fields.marksAt
  have load := h.world.load 240#64 8 (by decide) (by decide)
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace marks : readLE mem (T.place + 240#64) 8 = T.marks := marks
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r25 : q 25 = word (i / 8) := (kept 25 (by decide)).trans mark
  have second : q 9 + 32 = T.place + 240#64 := by rw [r9, BitVec.add_assoc]; rfl
  rv_window code ex
  simp only [second, marks, r25]
  exact ⟨load, _, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, rfl⟩

/-- The code sets or clears the age. -/
theorem ageSite (h : At p sp T I cell guard base r (live r f T sp cell) 1206#64 t)
    (lt : i < T.size) (index : f 18 = word i) : CheckedArrives p t (fun u => ∃ f,
      CallSite sp (live r f T sp cell) (here + 1232#64) u ∧
        Changes [(T.epochs + word (8 * (i / 64)), 8)] t.mem u.mem) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have small := h.world.layout.small
  have ages := h.world.fields.epochsAt
  have load := h.world.load 248#64 8 (by decide) (by decide)
  have age := h.world.epoch lt
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace ages : readLE mem (T.place + 248#64) 8 = T.epochs := ages
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r18 : q 18 = word i := (kept 18 (by decide)).trans index
  have first : q 9 + 40 = T.place + 248#64 := by rw [r9, BitVec.add_assoc]; rfl
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  rv_window code ex
  simp only [first, ages, r18, Core.CacheIndex.signed (lt.trans small)]
  refine ⟨load, age.1, ?_⟩
  split
  · rv_window code ex
    refine storeAway age.2 code ex fun heap keep code => ?_
    rv_window code ex
    exact arriveSelf ⟨⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩, keep⟩
  · rv_window code ex
    exact storeAway age.2 code ex fun heap keep _ =>
      arriveSelf ⟨⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩, keep⟩

/-- The entry goes to a free place. -/
theorem store (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (live r f T sp cell) 1150#64 t) (held : Held T P sp t.mem)
    (lt : i < T.size) (index : f 23 = word i) (mark : f 25 = word (i / 8)) (slots : f 24 = T.slots)
    (next : ∀ u f, At p sp T I cell guard base r (live r f T sp cell) 1232#64 u →
      Held T P sp u.mem → Served p lib post u) : Served p lib post t := by
  obtain ⟨u, path, g, index, mark, call, a0, a1, a2⟩ := storeSite h lt index mark slots
  refine .code path (copySlot srv h.world call (by decide) a0 a1 a2 lt 320#64 (by decide)
    (by decide) (.inl ⟨rfl, rfl⟩) fun v site keep copied => ?_)
  have h2 := h.next (qs := [T.slotRange]) (fun _ mem => mem) site
    (keep.parts fun x mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨x, List.mem_append_left _ mem, .refl⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨T.slotRange, by simp, CacheTable.slot_part h.world.layout lt⟩)
    (by decide) (by simp [CacheTable.moving])
  have held2 := held.put h.world keep lt copied
  obtain ⟨w, path2, call, target⟩ := markSite h2 mark
  refine .code path2 (h2.world.marking srv (by decide) (by simp) call (by decide)
    (target ▸ CacheTable.mark_part h2.world.layout lt) fun x site keep => ?_)
  have h3 := h2.next (fun _ mem => mem) site keep (by decide) (by simp [CacheTable.moving])
  have held3 := held2.after h2.world keep (by decide) (by simp) (by decide) (by decide)
    (by decide)
  obtain ⟨y, path3, g, site, keep⟩ := ageSite h3 lt index
  replace keep : Changes (spots sp [] ++ [T.epochRange]) x.mem y.mem := keep.parts fun x mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨T.epochRange, by simp [spots], CacheTable.epoch_part h3.world.layout lt⟩
  exact .code path3 (next y g
    (h3.next (fun _ mem => mem) site keep (by decide) (by simp [CacheTable.moving]))
    (held3.after h3.world keep (by decide) (by simp) (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.CacheInsert
