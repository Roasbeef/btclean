import BtcLean.Impl.ISA.RV64.CacheInsert
import BtcLean.Impl.ISA.RV64.CacheStoreEnter

/-!
  # A new entry in Core's signature cache on RV64

  This is the proof about the machine code of SignatureCache::Set.

  Checked claims:
  * The function returns to its caller. It changes its stack block and the
    table.
  * If every entry of the table and the new entry meet a condition, then every
    entry of the table meets it afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.CacheStore

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CacheTables
open Core (CacheImports CacheTable)
open CoreSpend (Calling CallSite)
open CoreSha (Service)
open BtcLean.Impl.ISA.Tokenizer (word)
open ShaReply (argument)
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (saved_all aligned_add)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base m : Memory} {r : Nat → Word} {t : State} {lib : Library} {post : State → Prop}
  {P : List UInt8 → Prop}

/-- The code passes the entry to memcpy. -/
theorem copySite (h : At p sp T I cell guard base r (live r T I cell) 68#64 t) :
    CheckedArrives p t (fun u =>
      Calling sp (live r T I cell) t.mem Service.copy.base (here + 86#64) u ∧
      u.regs 10 = sp ∧ u.regs 11 = r 11 ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .set)
  have point := h.point
  rv_tap_open point env t here coreRV64SignatureCacheSet as q mem top kept change code ex
  have r20 : q 20 = r 11 := kept 20 (by decide)
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, top, r20, rfl⟩

/-- The code passes the copy to the insertion. -/
theorem insertSite (h : At p sp T I cell guard base r (live r T I cell) 86#64 t)
    (copy : t.regs 10 = sp) : CheckedArrives p t (fun u =>
      Calling sp (live r T I cell) t.mem CacheInsert.here (here + 96#64) u ∧
      u.regs 10 = T.place + 208#64 ∧ u.regs 11 = sp) := by
  have env := h.env (h.world.linked .set)
  have point := h.point
  rv_tap_open point env t here coreRV64SignatureCacheSet as q mem top kept change code ex
  replace copy : q 10 = sp := copy
  have r8 : q 8 = T.place := kept 8 (by decide)
  rv_window code ex
  simp only [r8, copy]
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, rfl, rfl⟩

/-- The stack guard is intact. The function returns, or it goes on with the
code that releases the lock. -/
theorem leave (h : At p sp T I cell guard base r (live r T I cell) 96#64 t)
    (even : r 1 &&& ~~~1 = r 1) : ∃ u, CheckedTrace p t u ∧ u.mem = t.mem ∧
      (CallSite (sp + 96#64) r (r 1) u ∨
        Calling (sp + 96#64) r t.mem I.unlock (r 1) u ∧ u.regs 10 = T.lock.1) := by
  have env := h.env (h.world.linked .set)
  have open_ := h.world.guardCell.area
  have value := h.world.guardCell.at_
  have round := h.world.round
  have point := h.point
  have held := h.kept
  have slot := h.world.unlockSlot
  have target := h.world.even.2.2
  rv_tap_open point env t here coreRV64SignatureCacheSet as q mem top kept change code ex
  have r9 : q 9 = cell := kept 9 (by decide)
  have r18 : q 18 = I.threads := kept 18 (by decide)
  have r19 : q 19 = T.place + 304#64 := kept 19 (by decide)
  have stored : readLE mem (sp + 40#64) 8 = guard := held.guard
  replace value : readLE mem cell 8 = guard := value
  have load : DataAccess p.readable (here + 10017518#64) 8 := ⟨by decide, slot.area.1⟩
  have link : readLE mem (here + 10017518#64) 8 = I.unlock := slot.at_
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨ra, s0, s1, s2, s3, s4, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [8, 9, 18, 19, 20]) : q j = r j := by
    rw [kept j mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    simp [live, no]
  change CheckedArrives p _ _
  rv_block code
  rw [top]
  refine ⟨(env.get (o := 40#64) (n := 8) (by decide)), by rw [r9]; exact ⟨round, open_.1⟩, ?_⟩
  rw [r9, r18, value, show sp + 40 = sp + 40#64 from rfl, stored]
  by_cases none : I.threads = 0
  · simp (config := { decide := true }) only [none, BitVec.xor_self, ↓reduceIte, BitVec.reduceAdd]
    rv_block code
    simp (config := { decide := true }) only [BitVec.reduceAdd]
    rv_block code
    rw [top]
    iterate 6 refine ⟨env.get (by decide), ?_⟩
    refine ⟨_, .refl, rfl, .inl ⟨(congrArg (· &&& ~~~1) ra).trans even, rfl, saved_all.mpr ?_⟩⟩
    simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    refine ⟨?_, ?_, s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact old _ (by decide) (by decide)
  · simp only [beq_iff_eq, none, BitVec.xor_self, ↓reduceIte, BitVec.reduceAdd]
    rv_block code
    simp (config := { decide := true }) only [BitVec.reduceAdd]
    rv_block code
    rw [top]
    iterate 6 refine ⟨env.get (by decide), ?_⟩
    simp only [BitVec.reduceNeg, BitVec.reduceAdd, link]
    refine ⟨load, _, .refl, rfl, .inr ⟨⟨target, rfl, ra, rfl, saved_all.mpr ?_⟩, r19⟩⟩
    simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    refine ⟨?_, ?_, s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact old _ (by decide) (by decide)

/-- `SignatureCache::Set` returns to its caller. If the entries of the table
and the new entry meet the condition, then all entries meet it afterwards. -/
theorem store (srv : Serves lib p T I) (w : World p frame.zone sp T I cell guard m)
    (top : r 2 = sp + 96#64) (place : r 10 = T.place) (even : r 1 &&& ~~~1 = r 1)
    (entry : StackBlock.Foreign p.readable frame.zone sp (r 11) 32)
    (still : Clear [T.lock] (r 11) 32)
    (sound : T.Sound P m) (ok : P (argument m (r 11) 32#64))
    (next : ∀ u, CallSite (sp + 96#64) r (r 1) u →
      Changes (spots sp [frame.zone] ++ T.moving) m u.mem → T.Sound P u.mem →
      Served p lib post u) : Served p lib post ⟨here, r, m⟩ := by
  have start {off : Word} {t : State}
      (pt : Point routine sp (framed m sp guard r) [] (live r T I cell) off t) :
      At p sp T I cell guard m r (live r T I cell) off t ∧
        Changes (spots sp [(40#64, 56)] ++ []) m t.mem := by
    refine ⟨Body.start (F := frame) w pt (framed_changes m sp guard r) (by decide)
      (framed_kept m sp guard r), ?_⟩
    simpa [funext fun x => pt.mem x (by simp [Outside])] using framed_changes m sp guard r
  have calm {t u : Memory} {os : List (Word × Nat)} {qs : List (Word × Nat)}
      (keep : Changes (spots sp os ++ qs) t u) (small : StackBlock.Within frame.zone os)
      (sub : ∀ q ∈ qs, q ∈ [T.lock]) (sound : T.Sound P t) (ok : P (argument t (r 11) 32#64)) :
      T.Sound P u ∧ P (argument u (r 11) 32#64) := by
    have slots : Clear (spots sp os ++ qs) T.slots (32 * T.size) := fun x mem =>
      (List.mem_append.mp mem).elim ((w.own T.slotRange (by simp)).2.2.clear small x)
        fun mem => w.layout.quietSlots x (by
          rw [List.mem_singleton.mp (sub x mem)]; simp [CacheTable.quiet])
    have gap : Clear (spots sp os ++ qs) (r 11) 32 := fun x mem =>
      (List.mem_append.mp mem).elim (entry.2.clear small x) fun mem => still x (sub x mem)
    refine ⟨sound.after w.layout keep slots, ?_⟩
    rw [keep.argument (len := 32#64) gap]
    exact ok
  have main (t : State) (h : At p sp T I cell guard m r (live r T I cell) 68#64 t)
      (sound : T.Sound P t.mem) (ok : P (argument t.mem (r 11) 32#64)) :
      Served p lib post t := by
    obtain ⟨u, path, call, a0, a1, a2⟩ := copySite h
    have under : StackBlock.Within frame.zone [low] := by decide
    have room : Span p.writable sp 32 ∧ DisjointRead (sp + low.1) low.2 sp 32 := by
      have one : Span p.writable (sp + 0#64) 32 := part h.world.write 0#64 32 (by decide)
      have two : DisjointRead (sp + low.1) low.2 (sp + 0#64) 32 := .atOffsets _ (by decide)
      rw [BitVec.add_zero] at one two
      exact ⟨one, two⟩
    have gap : DisjointRead sp 32 (r 11) 32 := by
      have := entry.2.clear (os := [(0#64, 32)]) (by decide) (sp + 0#64, 32) (by simp [spots])
      rwa [BitVec.add_zero] at this
    refine .code path (h.world.copy srv under call (by decide) a0 a1 a2 (by decide) room
      ⟨entry.1, away entry.2 under⟩ gap fun v site keep copied same => ?_)
    replace keep : Changes (spots sp [low, (0#64, 32)] ++ []) t.mem v.mem := by
      simpa [spots] using keep
    have h2 := h.next (fun _ mem => mem) site keep (by decide) (by simp)
    have sound2 := (calm keep (by decide) (by simp) sound ok).1
    obtain ⟨x, path2, call, a0, a1⟩ := insertSite h2 same
    refine .code path2 ?_
    have shape : sp + 18446744073709551296#64 + 320#64 = sp := by
      rw [BitVec.add_assoc]; exact BitVec.add_zero sp
    have nested := h2.world.nested (d := 18446744073709551296#64)
      (y := CacheInsert.frame.zone) (by decide) (by decide)
    obtain ⟨pc, q, mem⟩ := x
    obtain rfl : pc = CacheInsert.here := call.pc
    obtain rfl : mem = v.mem := call.mem
    refine CacheInsert.insert srv nested (call.top.trans shape.symm) a0 (a1.trans shape.symm)
      (by rw [show q 1 = here + 96#64 from call.link]; decide) sound2
      (by rw [shape, copied]; exact ok) fun y site keep sound3 => ?_
    rw [shape] at site
    replace keep : Changes (spots sp [(18446744073709547136#64, 4512)] ++ T.moving) v.mem
        y.mem := by
      refine keep.parts fun x mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst mem
        refine ⟨(sp + 18446744073709547136#64, 4512), by simp [spots], ?_⟩
        rw [BitVec.add_assoc]
        exact .refl
      · exact ⟨x, List.mem_append_right _ mem, .refl⟩
    have h3 := h2.next (off' := 96#64) (fun _ mem => mem)
      ⟨site.pc.trans call.link, site.top, fun j mem => (site.kept j mem).trans (call.kept j mem)⟩
      keep (by decide) (by simp)
    obtain ⟨z, path3, mem, site | ⟨call, a0⟩⟩ := leave h3 even
    · exact .code path3 (next z site (mem ▸ h3.mem) (mem ▸ sound3))
    have outer := h3.world.nested (d := 96#64) (y := low) (by decide) (by decide)
    have link : (r 1).toNat % 2 = 0 := by
      have odd : r 1 &&& 1 = 0 := by rw [← even]; bv_decide
      have := congrArg BitVec.toNat odd
      rw [BitVec.toNat_and] at this
      simpa [Nat.and_one_is_mod] using this
    refine .code path3 (outer.locking srv (by decide) (.inr (.inr rfl)) call link a0
      fun z' site keep _ => ?_)
    replace keep : Changes (spots sp [(18446744073709547616#64, 4096)] ++ [T.lock]) y.mem
        z'.mem := by
      refine keep.parts fun x mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
        subst mem
        refine ⟨(sp + 18446744073709547616#64, 4096), by simp [spots], ?_⟩
        rw [BitVec.add_assoc]
        exact .refl
      · exact ⟨x, List.mem_append_right _ mem, .refl⟩
    have slots : Clear (spots sp [(18446744073709547616#64, 4096)] ++ [T.lock]) T.slots
        (32 * T.size) := fun x mem =>
      (List.mem_append.mp mem).elim ((w.own T.slotRange (by simp)).2.2.clear (by decide) x)
        fun mem => w.layout.quietSlots x (by
          rw [List.mem_singleton.mp mem]; simp [CacheTable.quiet])
    refine next z' site (h3.mem.trans (keep.parts fun x mem => ?_))
      (sound3.after w.layout keep slots)
    rcases List.mem_append.mp mem with mem | mem
    · simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
      subst mem
      exact ⟨(sp + frame.zone.1, frame.zone.2), by simp [spots], .offsets (by decide)⟩
    · exact ⟨x, List.mem_append_right _ (by
        rw [List.mem_singleton.mp mem]; simp [CacheTable.moving]), .refl⟩
  obtain ⟨t, path, ⟨-, pt⟩ | ⟨-, pt⟩⟩ := enter w top place
  · obtain ⟨h, keep⟩ := start pt
    obtain ⟨sound, ok⟩ := calm keep (by decide) (by simp) sound ok
    exact .code path (main t h sound ok)
  · obtain ⟨h, keep⟩ := start pt
    obtain ⟨sound, ok⟩ := calm keep (by decide) (by simp) sound ok
    refine .code path (lock srv h fun u h keep => ?_)
    obtain ⟨sound, ok⟩ := calm keep (by decide) (by simp) sound ok
    exact main u h sound ok

end BtcLean.Impl.ISA.RV64.CacheStore
