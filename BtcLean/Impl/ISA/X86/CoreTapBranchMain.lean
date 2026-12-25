import BtcLean.Impl.ISA.Core.BranchOrder
import BtcLean.Impl.ISA.X86.CoreTapBranchSites
import BtcLean.Impl.ISA.X86.CoreTapClose
import BtcLean.Script.Taproot.Hash

/-!
  # x86-64 ComputeTapbranchHash

  Both arguments are spans. Every caller in the script interpreter passes 32
  bytes each, and the theorem has this as a premise.

  Checked claims:
  * From its entry to its return the function computes the TapBranch hash of
    two 32-byte arguments in either order.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapBranch

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Taproot (tapBranchHash)
open Core.Bip341 (tagPrefix tagPrefix_length)
open CoreSha (library)
open CoreTap (clear slot)
open Eval.WitnessHash (below below_eq codeAway linkIn)
open Hasher
open ShaReply (argument)
open StackBlock (spots spots_mono clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp dst left right : Word} {s : State}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (0#64, 104)]

/-- From the call of Finalize on, the routine returns the digest. -/
private theorem close (r : CoreTap.Request routine "TapBranch" tagged p sp s dst)
    {m : Memory} {t : State} {bytes : List UInt8}
    (done : Changes (spots sp [(0, 168)]) s.mem m)
    (held : Slots m sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)))
    (h : Stage routine sp s.fsBase m (ranges dst sp work) 0#64 (put (early s.regs) 15 sp) bytes
      214#64 t) :
    Served p (library p) (CoreTap.Reply routine sp s dst (Sha256.sha256 bytes)) t := by
  have in0 : Within routine [(0, 168)] := by decide
  have inside : Within routine work := by decide
  have env1 := (r.env (by decide)).within done in0
  have w : Writer routine p sp 0#64 m (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide)).result r.write
  refine h.deliver w inside (by simp) r.dest
    (finalSite h.toPoint (w.env.after h.mem w.own) rfl r.destArg r.write) (by decide)
    fun u hu digest => ?_
  replace held := held.changes hu.mem (lo := 104#64) (n := 64)
    (slot r.dest _ _ (by decide) (by decide)) (by simp [saved])
  obtain ⟨-, v, path, site, mem, res⟩ := finish hu (w.env.after hu.mem w.own) r.room held
    r.guard.1 (r.guarded done in0 inside hu.mem)
    (r.linked done hu.mem (by decide) (by decide)) r.link r.destArg
  refine .code path (.done (r.close done in0 inside (mem ▸ hu.mem) ?_ res (by rw [mem, digest])))
  rw [BitVec.add_assoc]
  exact site

/-- From its entry to its return, x86-64 ComputeTapbranchHash computes the
TapBranch hash of two 32-byte arguments. -/
theorem computeTapbranchHash (sha : lib.Covers (library p))
    (order : lib.Covers (Compare.library p))
    (r : CoreTap.Request routine "TapBranch" tagged p sp s dst)
    (stub : Mapped Compare.base coreAMD64MemcmpPLT s.mem ∧
      UserSpan p.executable Compare.base coreAMD64MemcmpPLT.size)
    (leftArg : s.regs 6 = left) (leftLen : s.regs 2 = 32#64) (rightArg : s.regs 1 = right)
    (rightLen : s.regs 8 = 32#64)
    (leftArea : Foreign routine p sp left 32) (rightArea : Foreign routine p sp right 32)
    (leftApart : DisjointRead dst 32 left 32) (rightApart : DisjointRead dst 32 right 32) :
    Served p lib (CoreTap.Reply routine sp s dst
      (tapBranchHash (argument s.mem left 32#64) (argument s.mem right 32#64))) s := by
  subst leftArg rightArg
  have env0 := r.env (by decide)
  obtain ⟨-, u, path1, m, call, a7, a6, a2, done, held, words⟩ :=
    enter (f := s.flags) (fs := s.fsBase) env0.text r.room r.top r.guard r.tagArea leftLen
      rightLen
  rw [show (⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0, 168)] := by decide
  have inside : Within routine work := by decide
  have env1 := env0.within done in0
  have w : Writer routine p sp 0#64 m (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide)).result r.write
  have listed : below ∈ work ∧ ((0#64, 104) : Word × Nat) ∈ work := by simp
  have size (a : Word) : (argument s.mem a 32#64).length = 32 := by
    simp [argument]
  have prior := r.seeded (c := 0#64) done in0 (by simpa using words)
  have linked : Changes (spots sp [below]) m u.mem :=
    call.mem ▸ linkIn sp _ m (by simp [spots])
  have old {a : Word} (area : Foreign routine p sp a 32) :
      argument u.mem a 32#64 = argument s.mem a 32#64 :=
    (linked.argument (area.2.clear (by decide))).trans (done.argument (area.2.clear in0))
  have low : u.regs 4 - 4096 = sp + below.1 := by rw [call.top, below_eq]
  have bottom : sp - 8 - BitVec.ofNat 64 4096 = sp + below.1 := below_eq sp
  have ready : (Compare.library p).ready u := by
    refine ⟨call.pc, ?_, call.entry (path1.direction.trans r.direction) r.room.aligned
      (by decide) (bottom ▸ env1.load _ _ (by decide)) (bottom ▸ env1.store _ _ (by decide)),
      ?_, ?_⟩
    · refine ⟨linked.mapped (fun q mem => ?_) (done.mapped (fun q mem => ?_) stub.1), stub.2⟩ <;>
        rw [List.mem_singleton.mp mem]
      · exact codeAway (env1.store below.1 below.2 (by decide)) stub.2
      · exact codeAway (env0.store 0 168 (by decide)) stub.2
    · rw [CoreSha.Below, low, a7, a2]
      exact ⟨leftArea.1, leftArea.2.clear inside (sp + below.1, below.2) (by simp [spots])⟩
    · rw [CoreSha.Below, low, a6, a2]
      exact ⟨rightArea.1, rightArea.2.clear inside (sp + below.1, below.2) (by simp [spots])⟩
  refine .code path1 (.cover order ready fun v reply => ?_)
  obtain ⟨back, delta, sign⟩ := reply
  rw [low] at delta
  have site := call.returned back
  have kept : Changes (spots sp [below]) m v.mem :=
    linked.trans (StackBlock.spots_cover (os := [(below.1, 4096)]) delta (by decide))
  have h3 : Stage routine sp s.fsBase m (ranges dst sp work) 0#64 (early s.regs)
      (tagPrefix "TapBranch") 164#64 v :=
    ⟨⟨site.pc, site.top, site.kept, site.tls, site.direction,
      (spots_mono kept (by simp)).mono fun q mem => List.mem_cons_of_mem _ mem⟩,
      prior.changes kept (clearSpot sp (0#64) 104 (by decide))⟩
  have hash : tapBranchHash (argument s.mem (s.regs 6) 32#64) (argument s.mem (s.regs 1) 32#64) =
      Sha256.sha256 (tagPrefix "TapBranch" ++
        if ((v.regs 0).truncate 32).toInt < 0 then
          argument s.mem (s.regs 6) 32#64 ++ argument s.mem (s.regs 1) 32#64
        else argument s.mem (s.regs 1) 32#64 ++ argument s.mem (s.regs 6) 32#64) := by
    refine Core.Memcmp.Result.branch ?_
    rw [← old leftArea, ← old rightArea]
    unfold Core.Memcmp.Response at sign
    rw [a7, a6, a2] at sign
    exact sign
  rw [hash]
  refine Served.widen ?_ sha
  obtain ⟨user, x, path, first⟩ := orderSite h3.toPoint (w.env.after h3.mem w.own) leftLen rightLen
  have at_ {a : Word} (area : Foreign routine p sp a 32) :
      argument m a 32#64 = argument s.mem a 32#64 := done.argument (area.2.clear in0)
  by_cases neg : ((v.regs 0).truncate 32).toInt < 0
  · simp only [neg, ↓reduceIte] at first ⊢
    refine h3.direct w inside listed ⟨user, x, path, first⟩ leftArea leftApart
      (at_ leftArea) (by rw [tagPrefix_length, size]; decide) (by decide)
      fun s4 h4 => ?_
    refine h4.direct w inside listed
      (secondSite true h4.toPoint (w.env.after h4.mem w.own) rfl leftLen rightLen)
      rightArea rightApart (at_ rightArea)
      (by rw [List.length_append, tagPrefix_length, size, size]; decide) (by decide)
      fun s5 h5 => ?_
    refine Served.block (jumpSite h5.toPoint (w.env.after h5.mem w.own)) fun s6 h6 => ?_
    rw [← List.append_assoc]
    exact close r done held ⟨h6.1, h6.2 ▸ h5.data⟩
  · simp only [neg, ↓reduceIte] at first ⊢
    refine h3.direct w inside listed ⟨user, x, path, first⟩ rightArea rightApart
      (at_ rightArea) (by rw [tagPrefix_length, size]; decide) (by decide) fun s4 h4 => ?_
    refine h4.direct w inside listed
      (secondSite false h4.toPoint (w.env.after h4.mem w.own) rfl leftLen rightLen)
      leftArea leftApart (at_ leftArea)
      (by rw [List.length_append, tagPrefix_length, size, size]; decide) (by decide)
      fun s5 h5 => ?_
    rw [← List.append_assoc]
    exact close r done held h5

end BtcLean.Impl.ISA.X86.CoreTapBranch
