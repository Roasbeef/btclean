import BtcLean.Impl.ISA.RV64.CacheInsertCopy
import BtcLean.Impl.ISA.RV64.CacheInsertPick

/-!
  # A move in Core's signature cache on RV64

  The code swaps the current entry with the entry at the chosen place. It uses
  three calls of memcpy and a buffer in the frame.

  Checked claims:
  * After the swap every entry of the table and the current entry meet the
    condition of the cache.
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

/-- The facts survive when the current entry gets another value. -/
theorem Held.swap {m heap : Memory} (h : Held T P sp m)
    (w : World p frame.zone sp T I cell guard m)
    (keep : Changes (spots sp [low, (320#64, 32)]) m heap)
    (fresh : P (argument heap (sp + 320#64) 32#64)) : Held T P sp heap := by
  replace keep : Changes (spots sp [low, (320#64, 32)] ++ []) m heap := by simpa using keep
  refine ⟨h.locs.after keep (clearFrame w _ _ (by simp) (by decide) (by decide)), fun k few => ?_,
    h.sound.after w.layout keep (clearSlots w (by decide) (by simp)), fresh⟩
  have clear := clearFrame (qs := []) (os := [low, (320#64, 32)]) w 0#64 48 (by simp) (by decide)
    (by decide)
  rw [BitVec.add_zero] at clear
  rw [keep.read (clear.field (8 * k) 8 (by omega))]
  exact h.links k few

/-- The code passes the current entry and its new place to memcpy. -/
theorem swapSite (h : At p sp T I cell guard base r (live r f T sp cell) 648#64 t)
    (place : f 24 = T.slot i) : CheckedArrives p t (fun u =>
      Calling sp (live r f T sp cell) t.mem Service.copy.base (here + 664#64) u ∧
      u.regs 10 = T.slot i ∧ u.regs 11 = sp + 320#64 ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  have r8 : q 8 = sp + 320#64 := kept 8 (by decide)
  have r24 : q 24 = T.slot i := (kept 24 (by decide)).trans place
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, r24, r8, rfl⟩

/-- The code passes the buffer and the current entry to memcpy. -/
theorem backSite (h : At p sp T I cell guard base r (live r f T sp cell) 664#64 t)
    (fixed : Fixed sp f) : CheckedArrives p t (fun u =>
      Calling sp (live r f T sp cell) t.mem Service.copy.base (here + 680#64) u ∧
      u.regs 10 = sp + 320#64 ∧ u.regs 11 = sp + 168#64 ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  have r8 : q 8 = sp + 320#64 := kept 8 (by decide)
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, r8, r18, rfl⟩

/-- The swap. The number of moves stays in the frame. -/
theorem move (srv : Serves lib p T I) {n : Word}
    (h : At p sp T I cell guard base r (live r f T sp cell) 560#64 t) (held : Held T P sp t.mem)
    (fixed : Fixed sp f) (slots : f 24 = T.slots) (turn : readLE t.mem (sp + 48#64) 8 = n)
    (next : ∀ u f, ∀ i < T.size, Fixed sp f → f 19 = word i → f 23 = word i →
      At p sp T I cell guard base r (live r f T sp cell) 680#64 u → Held T P sp u.mem →
      readLE u.mem (sp + 48#64) 8 = n → Served p lib post u) : Served p lib post t := by
  obtain ⟨u, path, mem, j, few, index, h⟩ := pick h fixed
  rw [← mem] at held turn
  obtain ⟨i, lt, v, path2, g, fixed, place, one, two, call, a0, a1, a2⟩ :=
    moveSite h few index held.locs fixed slots
  refine .code (path.trans path2) (copySlot srv h.world call (by decide) a0 a1 a2 lt 168#64
    (by decide) (by decide) (.inr ⟨rfl, rfl⟩) fun w site keep copied => ?_)
  replace keep : Changes (spots sp [low, (168#64, 32)] ++ []) u.mem w.mem := by
    simpa [spots] using keep
  have h2 := h.next (fun _ mem => mem) site keep (by decide) (by simp)
  have held2 := held.after h.world keep (by decide) (by simp) (by decide) (by decide) (by decide)
  have turn2 : readLE w.mem (sp + 48#64) 8 = n :=
    (keep.read (clearFrame h.world 48#64 8 (by simp) (by decide) (by decide))).trans turn
  have old : P (argument w.mem (sp + 168#64) 32#64) := copied ▸ held.sound i lt
  obtain ⟨x, path3, call, a0, a1, a2⟩ := swapSite h2 place
  refine .code path3 (copySlot srv h2.world call (by decide) a0 a1 a2 lt 320#64
    (by decide) (by decide) (.inl ⟨rfl, rfl⟩) fun y site keep copied => ?_)
  have wide : Changes (spots sp [low] ++ [T.slotRange]) w.mem y.mem := keep.parts fun x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨x, List.mem_append_left _ mem, .refl⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨T.slotRange, by simp, CacheTable.slot_part h.world.layout lt⟩
  have sub : ∀ q ∈ [T.slotRange], q ∈ T.moving := by simp [CacheTable.moving]
  have h3 := h2.next (fun _ mem => mem) site wide (by decide) sub
  have held3 := held2.put h2.world keep lt copied
  have turn3 : readLE y.mem (sp + 48#64) 8 = n :=
    (wide.read (clearFrame h2.world 48#64 8 sub (by decide) (by decide))).trans turn2
  have old3 : P (argument y.mem (sp + 168#64) 32#64) := by
    rw [wide.argument (len := 32#64) (clearFrame h2.world _ _ sub (by decide) (by decide))]
    exact old
  obtain ⟨z, path4, call, a0, a1, a2⟩ := backSite h3 fixed
  refine .code path4 (h3.world.copy srv (by decide) call (by decide) a0 a1 a2 (by decide)
    ⟨part h3.world.write 320#64 32 (by decide), .atOffsets _ (by decide)⟩
    ⟨part h3.world.read 168#64 32 (by decide), .atOffsets _ (by decide)⟩
    (.atOffsets _ (by decide)) fun s site keep copied _ => ?_)
  replace keep : Changes (spots sp [low, (320#64, 32)]) y.mem s.mem := by
    simpa [spots] using keep
  have h4 := h3.write (fun _ mem => mem) site keep (by decide)
  have held4 := held3.swap h3.world keep (copied ▸ old3)
  refine next s g i lt fixed one two h4 held4 ?_
  exact (keep.read (StackBlock.clearSpot sp 48#64 8 (by decide))).trans turn3

end BtcLean.Impl.ISA.RV64.CacheInsert
