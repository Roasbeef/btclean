import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.SchnorrHashStage
import BtcLean.Impl.ISA.RV64.WitnessHashFields
import BtcLean.Impl.ISA.RV64.WitnessHashPair

/-!
  # The return of RV64 SignatureHashSchnorr

  The digest is copied to the caller's buffer. Both results then reach
  the guard check and the epilogue.


  Checked claims:
  * The result buffer receives the SHA-256 hash of the message.
  * With the saved slots and the guard intact, control returns to the
    caller's link with the callee-saved registers restored.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.WitnessHash (below saved_all wipe wipe_changes)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots clearSpot)
open ShaReply (argument)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard dst src : Word} {m : Memory} {g r : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {k : Nat} {post : State → Prop} {bytes : List UInt8}

/-- The digest buffer is cleared and passed to Finalize. -/
theorem finalSite (h : Point routine sp m rs g 482#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .finalize sp (put g 8 (sp + 88#64))
      (wipe t.mem sp [88#64, 96#64, 104#64, 112#64]) (sp + ctxAt) 500#64 u ∧
        u.regs 11 = sp + 88#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_writes kept with [put_apply]⟩, rfl⟩

/-- The digest is passed to memcpy. -/
theorem copySite (h : Point routine sp m rs g 500#64 t) (env : Env routine p sp t.mem)
    (from_ : g 8 = src) (to_ : g 20 = dst) :
    CheckedArrives p t (fun u => Call routine .copy sp g t.mem dst 516#64 u ∧
      u.regs 11 = src ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r8 : r 8 = src := (kept 8 (by decide)).trans from_
  have r20 : r 20 = dst := (kept 20 (by decide)).trans to_
  rv_window code ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r20, by rv_saved kept⟩, r8, rfl⟩

/-- The code goes on with the guard check. -/
theorem copyJump (h : Point routine sp m rs g 516#64 t) (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp m rs g 134#64 u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The digest of the message reaches the result buffer. -/
theorem delivered (env : Env routine p sp m) (h : At sp m g bytes k 482#64 t)
    (ctx : g 24 = sp + ctxAt) (dest : g 20 = dst) (own : Span p.writable dst 32)
    (area : Foreign routine p sp dst 32)
    (next : ∀ u, Point routine sp m ((dst, 32) :: spots sp ((88#64, 32) :: writing))
      (put g 8 (sp + 88#64)) 134#64 u → argument u.mem dst 32#64 = Sha256.sha256 bytes →
      Served p (library p) post u) :
    Served p (library p) post t := by
  let os := (88#64, 32) :: writing
  have inside : Within routine os := by decide
  have w : Writer routine p sp ctxAt m (spots sp os) :=
    env.writer inside (by simp [os, writing]) (by simp [os, writing]) (by decide) (by decide)
      (by decide)
  have wide : Stage routine sp m (spots sp os) ctxAt g bytes 482#64 t :=
    ⟨⟨h.pc, h.top, h.kept, h.mem.mono fun r mem => List.mem_cons_of_mem _ mem⟩, h.data⟩
  refine wide.finalize w (dst := sp + 88#64) (finalSite wide.toPoint (h.live env) ctx)
    (wipe_changes (z := (88#64, 32)) (by decide) t.mem) (by simp [spots, os])
    (clearSpot sp ctxAt 104 (by decide)) (by simp [spots, os])
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide)) (by decide)
    fun t1 h1 d1 => ?_
  have all : ∀ r ∈ (dst, 32) :: spots sp os, Span p.writable r.1 r.2 := by
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact own
    · exact w.own r mem
  have h1' : Point routine sp m ((dst, 32) :: spots sp os) _ 500#64 t1 :=
    ⟨h1.pc, h1.top, h1.kept, h1.mem.mono fun r mem => List.mem_cons_of_mem _ mem⟩
  refine h1'.copy env all (List.mem_cons_of_mem _ (by simp [spots, os, writing]))
    (copySite h1' (env.within h1.mem inside) rfl dest) Changes.refl (by simp)
    (env.load 88#64 32 (by decide))
    ((area.2.clear inside) (sp + 88#64, 32) (by simp [spots, os])).flip
    (DisjointRead.atOffsets sp (by decide))
    ((area.2.clear inside) (sp + below.1, below.2) (by simp [spots, os, writing])) (by decide)
    fun t2 h2 d2 _ => ?_
  refine Served.block (copyJump h2 (env.after h2.mem all)) fun t3 h3 => ?_
  exact next t3 h3.1 (by rw [h3.2, d2]; exact d1)

/-- With the guard intact the routine continues at the epilogue. The
false result is set just before the check. -/
private theorem check (reject : Bool) (env : Env routine p sp m) (top : g 2 = sp)
    (held : Kept m sp guard r) (global : g 23 = cell) (live : DataAccess p.readable cell 8)
    (same : readLE m cell 8 = guard) :
    CheckedArrives p ⟨here + (if reject then 132#64 else 134#64), g, m⟩ (fun t =>
      t.pc = here + 148#64 ∧ t.mem = m ∧ t.regs 2 = sp ∧ t.regs 3 = g 3 ∧ t.regs 4 = g 4 ∧
      t.regs 27 = if reject then 0 else g 27) := by
  have code : Mapped here coreRV64SignatureHashSchnorr m := env.text.1
  have ex := env.text.2
  have own : readLE m (sp + 328) 8 = guard := held.guard
  cases reject
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    rv_window code ex
    simp only [top, global, own, same]
    refine ⟨env.get (by decide), live, ?_⟩
    simp only [BitVec.xor_self]
    exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

/-- The epilogue returns to the caller. -/
theorem leave (env : Env routine p sp m) (top : g 2 = sp) (held : Kept m sp guard r)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨here + 148#64, g, m⟩ (fun t =>
      t.pc = r 1 ∧ t.mem = m ∧ t.regs 2 = sp + 448#64 ∧ t.regs 10 = g 27 ∧
      ∀ j ∈ saved, t.regs j = if j = 3 ∨ j = 4 then g j else r j) := by
  have code : Mapped here coreRV64SignatureHashSchnorr m := env.text.1
  have exec : Need (some p) (fun p => TextAccess p here coreRV64SignatureHashSchnorr.size) :=
    Need.some.mpr env.text.2
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 13 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, ra, -⟩ := regs
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl, trivial, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨trivial, trivial, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩

/-- From the guard check the routine returns to the caller. -/
theorem finish (reject : Bool)
    (h : Point routine sp m rs g (if reject then 132#64 else 134#64) t)
    (env : Env routine p sp t.mem) (held : Kept t.mem sp guard r) (global : g 23 = cell)
    (live : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard)
    (even : r 1 &&& ~~~1 = r 1) (fixed : g 3 = r 3 ∧ g 4 = r 4) :
    ∃ u, CheckedTrace p t u ∧ u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 448#64 ∧
      u.regs 10 = (if reject then 0 else g 27) ∧ ∀ j ∈ saved, u.regs j = r j := by
  obtain ⟨pc, q, mem⟩ := t
  obtain ⟨at_, top, kept, -⟩ := h
  replace at_ : pc = here + (if reject then 132#64 else 134#64) := at_
  subst at_
  obtain ⟨⟨pc, q', mem'⟩, path, rfl, rfl, top', gp, tp, res⟩ :=
    check reject env top held ((kept 23 (by decide)).trans global) live same
  obtain ⟨before, u, more, -, last, rpc, rmem, rtop, out, regs⟩ := leave env top' held even
  refine ⟨u, path.trans (more.tail last), rpc, rmem, rtop, ?_, fun j mem => ?_⟩
  · have s11 : q 27 = g 27 := kept 27 (by decide)
    rw [← s11]
    exact out.trans res
  rw [regs j mem]
  split
  · next h =>
    rcases h with rfl | rfl
    · exact gp.trans ((kept 3 (by decide)).trans fixed.1)
    · exact tp.trans ((kept 4 (by decide)).trans fixed.2)
  · rfl

end BtcLean.Impl.ISA.RV64.SchnorrHash
