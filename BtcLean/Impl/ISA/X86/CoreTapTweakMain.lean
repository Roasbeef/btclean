import BtcLean.Impl.ISA.X86.CoreTapClose
import BtcLean.Impl.ISA.X86.CoreTapTweakSites
import BtcLean.Script.Taproot.Hash

/-!
  # x86-64 ComputeTapTweakHash

  Checked claims:
  * From its entry to its return the function computes the TapTweak hash of
    the internal key and the merkle root.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapTweak

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Taproot (tapTweak)
open Core.Bip341 (tagPrefix_length)
open CoreSha (library)
open CoreTap (slot)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)

set_option maxRecDepth 65536

variable {p : Permissions} {sp dst key root : Word} {s : State}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (112#64, 104)]

/-- From its entry to its return, x86-64 ComputeTapTweakHash computes the
TapTweak hash of the key and the root. -/
theorem computeTapTweakHash (r : CoreTap.Request routine "TapTweak" tagged p sp s dst)
    (keyArg : s.regs 6 = key) (rootArg : s.regs 2 = root) (some : root ≠ 0)
    (keyArea : Foreign routine p sp key 32) (rootArea : Foreign routine p sp root 32)
    (keyApart : DisjointRead dst 32 key 32) (rootApart : DisjointRead dst 32 root 32) :
    Served p (library p) (CoreTap.Reply routine sp s dst
      (tapTweak (argument s.mem key 32#64) (argument s.mem root 32#64))) s := by
  have env0 := r.env (by decide)
  obtain ⟨-, s1, path1, pc1, top1, kept1, tls1, a7, a6, a2, done, held, words⟩ :=
    enter (f := s.flags) (fs := s.fsBase) env0.text r.room r.top r.guard r.tagArea
      (rootArg ▸ some)
  rw [show (⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0, 248)] := by decide
  have inside : Within routine work := by decide
  have env1 := env0.within done in0
  have w : Writer routine p sp 112#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide)).result r.write
  have listed : below ∈ work ∧ ((112#64, 104) : Word × Nat) ∈ work := by simp
  have size (a : Word) : (argument s.mem a 32#64).length = 32 := by
    simp [argument]
  have h1 : Stage routine sp s.fsBase s1.mem (ranges dst sp work) 112#64 (live s.regs sp) _
      170#64 s1 := ⟨⟨pc1, top1, kept1, tls1, path1.direction.trans r.direction, Changes.refl⟩,
    r.seeded done in0 words⟩
  refine .code path1 ?_
  refine h1.direct w inside listed (keySite h1.toPoint env1 a7 (a6.trans keyArg) a2) keyArea
    keyApart (done.argument (keyArea.2.clear in0)) (by rw [tagPrefix_length, size]; decide)
    (by decide) fun s2 h2 => ?_
  refine h2.direct w inside listed (rootSite h2.toPoint (w.env.after h2.mem w.own) rfl rootArg)
    rootArea rootApart (done.argument (rootArea.2.clear in0))
    (by rw [List.length_append, tagPrefix_length, size, size]; decide) (by decide)
    fun s3 h3 => ?_
  refine h3.deliver w inside listed r.dest
    (finalSite h3.toPoint (w.env.after h3.mem w.own) rfl r.destArg r.write) (by decide)
    fun s4 h4 digest => ?_
  replace held := held.changes h4.mem (lo := 216#64) (n := 32)
    (slot r.dest _ _ (by decide) (by decide)) (by simp [saved])
  obtain ⟨-, s5, path5, site, mem5, res⟩ := finish h4 (w.env.after h4.mem w.own) r.room held
    r.guard.1 (r.guarded done in0 inside h4.mem)
    (r.linked done h4.mem (by decide) (by decide)) r.link r.destArg ⟨rfl, rfl, rfl⟩
  refine .code path5 (.done (r.close done in0 inside (mem5 ▸ h4.mem) ?_ res ?_))
  · rw [BitVec.add_assoc]; exact site
  · rw [mem5, digest, List.append_assoc]
    rfl

end BtcLean.Impl.ISA.X86.CoreTapTweak
