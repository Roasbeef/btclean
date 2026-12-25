import BtcLean.Impl.ISA.Core.BranchOrder
import BtcLean.Impl.ISA.RV64.CoreTapClose
import BtcLean.Impl.ISA.RV64.CoreTapBranchSites

/-!
  # RV64 ComputeTapbranchHash

  Checked claims:
  * From its entry to its return the function computes the TapBranch hash
    of its two arguments in either order.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapBranch

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Script.Taproot (tapBranchHash)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open Core.Bip341 (tagPrefix tagPrefix_length)
open CoreSha (library)
open CoreTap (clear slots_clear)
open Eval.WitnessHash (below below_eq codeAway)
open Hasher
open ShaReply (argument)
open StackBlock (spots clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell dst left right : Word} {s : State}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (32#64, 104)]

/-- From the call of Finalize on, the routine returns the digest. -/
private theorem close (r : CoreTap.Request routine "TapBranch" tagged p sp cell s dst)
    {m : Memory} {t : State} {bytes : List UInt8}
    (first : m = framed s.mem sp (readLE s.mem cell 8) s.regs)
    (h : Stage routine sp m (ranges dst sp work) 32#64 (live s.regs sp cell) bytes 160#64 t) :
    Served p (library p) (CoreTap.Reply routine sp s dst (Sha256.sha256 bytes)) t := by
  have in0 : Within routine [(0#64, 208)] := by decide
  have inside : Within routine work := by decide
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have held := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  rw [← first] at done held
  have w : Writer routine p sp 32#64 m (ranges dst sp work) :=
    ((r.env.within done in0).writer inside (by simp) (by simp) (by decide) (by decide)
      (by decide)).result r.write
  have to_ : live s.regs sp cell 18 = dst := r.destArg
  refine h.deliver w inside (by simp) r.dest
    (fillSite h.toPoint (w.env.after h.mem w.own) to_) (fun v hv env => finalSite hv env rfl to_)
    (by decide) fun u hu digest => ?_
  replace held := held.after hu.mem (slots_clear r.dest (by decide) (by decide))
  obtain ⟨v, path, pc, mem, top, res, kept⟩ := finish hu (w.env.after hu.mem w.own) held rfl
    ⟨r.round, r.guard.1⟩ (r.guarded done in0 inside hu.mem) r.link to_ (by
      intro j _ no
      simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at no
      simp [live, no])
  exact .code path (.done (r.close done in0 inside (mem ▸ hu.mem) pc top kept res
    (by rw [mem, digest])))

/-- From its entry to its return, RV64 ComputeTapbranchHash computes the
TapBranch hash of two 32-byte arguments. -/
theorem computeTapbranchHash (sha : lib.Covers (library p))
    (order : lib.Covers (Compare.library p))
    (r : CoreTap.Request routine "TapBranch" tagged p sp cell s dst)
    (stub : Mapped Compare.base coreRV64MemcmpPLT s.mem ∧
      TextAccess p Compare.base coreRV64MemcmpPLT.size)
    (leftArg : s.regs 11 = left) (leftLen : s.regs 12 = 32#64) (rightArg : s.regs 13 = right)
    (rightLen : s.regs 14 = 32#64)
    (leftArea : Foreign routine p sp left 32) (rightArea : Foreign routine p sp right 32)
    (leftApart : DisjointRead dst 32 left 32) (rightApart : DisjointRead dst 32 right 32) :
    Served p lib (CoreTap.Reply routine sp s dst
      (tapBranchHash (argument s.mem left 32#64) (argument s.mem right 32#64))) s := by
  subst leftArg rightArg
  obtain ⟨s1, path1, pc1, mem1, top1, kept1, args⟩ :=
    enter r.env r.top r.got r.gotEntry r.guard r.round
  rw [show (⟨here, s.regs, s.mem⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0#64, 208)] := by decide
  have inside : Within routine work := by decide
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  rw [← mem1] at done
  have env1 := r.env.within done in0
  have pt1 : Point routine sp s1.mem [] (early s.regs sp cell) 40#64 s1 :=
    ⟨pc1, top1, kept1, Changes.refl⟩
  obtain ⟨s2, path2, pc2, mem2, ra2, top2, kept2, b0, b1, b2⟩ := seedSite pt1 env1 r.tagArea args
    leftLen rightLen
  have w : Writer routine p sp 32#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide) (by decide)).result r.write
  have listed : below ∈ work ∧ ((32#64, 104) : Word × Nat) ∈ work := by simp
  have size (a : Word) : (argument s.mem a 32#64).length = 32 := by
    simp [argument]
  obtain ⟨grown, prior⟩ := r.seeded done in0 listed.2
  rw [← mem2] at grown prior
  have env2 := w.env.after grown w.own
  have old {a : Word} (area : Foreign routine p sp a 32) (apart : DisjointRead dst 32 a 32) :
      argument s2.mem a 32#64 = argument s.mem a 32#64 :=
    (grown.argument (clear area apart inside)).trans (done.argument (area.2.clear in0))
  have low : s2.regs 2 - 4096 = sp + below.1 := by rw [top2, below_eq]
  have ready : (Compare.library p).ready s2 := by
    refine ⟨pc2, ?_, by rw [top2]; exact r.env.aligned, by rw [ra2]; decide, ?_, ?_, ?_⟩
    · refine ⟨grown.mapped (fun q mem => codeAway (w.own q mem) stub.2.2)
        (done.mapped (fun q mem => ?_) stub.1), stub.2⟩
      rw [List.mem_singleton.mp mem]
      exact codeAway (r.env.store (0#64) 208 (by decide)) stub.2.2
    · rw [low]
      exact ⟨env1.load _ _ (by decide), env1.store _ _ (by decide)⟩
    · rw [CoreSha.Below, low, b0, b2]
      exact ⟨leftArea.1, leftArea.2.clear inside (sp + below.1, below.2) (by simp [spots])⟩
    · rw [CoreSha.Below, low, b1, b2]
      exact ⟨rightArea.1, rightArea.2.clear inside (sp + below.1, below.2) (by simp [spots])⟩
  refine .code (path1.trans path2) (.cover order ready fun v reply => ?_)
  obtain ⟨back, delta, sign, wide⟩ := reply
  rw [low] at delta
  have h3 : Stage routine sp s1.mem (ranges dst sp work) 32#64 (live s.regs sp cell)
      (tagPrefix "TapBranch") 130#64 v := by
    refine ⟨⟨back.pc.trans ra2, back.top.trans top2,
      fun j mem => (back.kept j mem).trans (kept2 j mem),
      grown.trans (delta.mono fun q mem => List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨below, listed.1, (List.mem_singleton.mp mem).symm⟩))⟩,
      prior.changes delta ?_⟩
    exact clearSpot (os := [below]) sp (32#64) 104 (by decide)
  have hash : tapBranchHash (argument s.mem (s.regs 11) 32#64) (argument s.mem (s.regs 13) 32#64) =
      Sha256.sha256 (tagPrefix "TapBranch" ++
        if ((v.regs 10).truncate 32).toInt < 0 then
          argument s.mem (s.regs 11) 32#64 ++ argument s.mem (s.regs 13) 32#64
        else argument s.mem (s.regs 13) 32#64 ++ argument s.mem (s.regs 11) 32#64) := by
    refine Core.Memcmp.Result.branch ?_
    rw [← old leftArea leftApart, ← old rightArea rightApart]
    unfold Core.Memcmp.Response at sign
    rw [b0, b1, b2] at sign
    exact sign
  rw [hash]
  refine Served.widen ?_ sha
  have live3 := w.env.after h3.mem w.own
  obtain ⟨u, path, site⟩ := orderSite h3.toPoint live3 rfl leftLen rightLen wide
  have at_ {a : Word} (area : Foreign routine p sp a 32) :
      argument s1.mem a 32#64 = argument s.mem a 32#64 := done.argument (area.2.clear in0)
  by_cases neg : ((v.regs 10).truncate 32).toInt < 0
  · simp only [neg, ↓reduceIte] at site ⊢
    refine h3.direct w inside listed ⟨u, path, site⟩ (leftArea) (leftApart)
      (at_ leftArea) (by rw [tagPrefix_length, size]; decide) (by decide)
      fun s4 h4 => ?_
    refine h4.direct w inside listed
      (secondSite true h4.toPoint (w.env.after h4.mem w.own) rfl leftLen rightLen)
      (rightArea) (rightApart) (at_ rightArea)
      (by rw [List.length_append, tagPrefix_length, size, size]; decide) (by decide)
      fun s5 h5 => ?_
    refine Served.block (jumpSite h5.toPoint (w.env.after h5.mem w.own)) fun s6 h6 => ?_
    rw [← List.append_assoc]
    exact close r mem1 ⟨h6.1, h6.2 ▸ h5.data⟩
  · simp only [neg, ↓reduceIte] at site ⊢
    refine h3.direct w inside listed ⟨u, path, site⟩ (rightArea)
      (rightApart) (at_ rightArea)
      (by rw [tagPrefix_length, size]; decide) (by decide) fun s4 h4 => ?_
    refine h4.direct w inside listed
      (secondSite false h4.toPoint (w.env.after h4.mem w.own) rfl leftLen rightLen)
      (leftArea) (leftApart) (at_ leftArea)
      (by rw [List.length_append, tagPrefix_length, size, size]; decide) (by decide)
      fun s5 h5 => ?_
    rw [← List.append_assoc]
    exact close r mem1 h5

end BtcLean.Impl.ISA.RV64.CoreTapBranch
