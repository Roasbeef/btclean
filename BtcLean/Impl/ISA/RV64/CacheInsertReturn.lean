import BtcLean.Impl.ISA.RV64.CacheInsertHeld

/-!
  # The return from the insertion into Core's signature cache on RV64

  Checked claims:
  * The stack guard is intact and the function returns to its caller with the
    caller's registers.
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

/-- The function returns. -/
theorem leave (h : At p sp T I cell guard base r (live r f T sp cell) 1232#64 t)
    (even : r 1 &&& ~~~1 = r 1) : ∃ u, CheckedTrace p t u ∧ CallSite (sp + 320#64) r (r 1) u ∧
      u.mem = t.mem := by
  have env := h.env (h.world.linked .insert)
  have open_ := h.world.guardCell.area
  have value := h.world.guardCell.at_
  have round := h.world.round
  have point := h.point
  have held := h.kept
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  have r20 : q 20 = cell := kept 20 (by decide)
  have stored : readLE mem (sp + 200#64) 8 = guard := held.guard
  replace value : readLE mem cell 8 = guard := value
  change CheckedArrives p _ _
  rv_block code
  rw [top]
  refine ⟨(env.get (o := 200#64) (n := 8) (by decide)), by rw [r20]; exact ⟨round, open_.1⟩, ?_⟩
  rw [r20, value, show sp + 200 = sp + 200#64 from rfl, stored]
  simp (config := { decide := true }) only [BitVec.xor_self, ↓reduceIte, BitVec.reduceAdd]
  rv_block code
  rw [top]
  iterate 13 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := regs
  refine ⟨_, .refl, ⟨(congrArg (· &&& ~~~1) ra).trans even, rfl, saved_all.mpr ?_⟩, rfl⟩
  simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  exact ⟨kept 3 (by decide), kept 4 (by decide), s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
