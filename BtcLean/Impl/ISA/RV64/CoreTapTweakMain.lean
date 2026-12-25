import BtcLean.Impl.ISA.RV64.CoreTapClose
import BtcLean.Impl.ISA.RV64.CoreTapTweakSites
import BtcLean.Script.Taproot.Hash

/-!
  # RV64 ComputeTapTweakHash

  Checked claims:
  * From its entry to its return the function computes the TapTweak hash of
    the internal key and the merkle root.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapTweak

open BtcLean.Impl.Btcd.RiscV (Word State readLE put DisjointRead)
open BtcLean.Script.Taproot (tapTweak)
open Core.Bip341 (tagPrefix_length)
open CoreSha (library)
open CoreTap (slots_clear)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell dst key root : Word} {s : State}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (112#64, 104)]

/-- From its entry to its return, RV64 ComputeTapTweakHash computes the
TapTweak hash of the key and the root. -/
theorem computeTapTweakHash (r : CoreTap.Request routine "TapTweak" tagged p sp cell s dst)
    (keyArg : s.regs 11 = key) (rootArg : s.regs 12 = root) (some : root ≠ 0)
    (keyArea : Foreign routine p sp key 32) (rootArea : Foreign routine p sp root 32)
    (keyApart : DisjointRead dst 32 key 32) (rootApart : DisjointRead dst 32 root 32) :
    Served p (library p) (CoreTap.Reply routine sp s dst
      (tapTweak (argument s.mem key 32#64) (argument s.mem root 32#64))) s := by
  obtain ⟨s1, path1, pc1, mem1, top1, kept1, a1, a2⟩ :=
    enter r.env r.top (rootArg ▸ some) r.got r.gotEntry r.guard r.round
  rw [show (⟨here, s.regs, s.mem⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0#64, 272)] := by decide
  have inside : Within routine work := by decide
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have held := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  rw [← mem1] at done held
  have env1 := r.env.within done in0
  have pt1 : Point routine sp s1.mem [] (live s.regs cell) 32#64 s1 :=
    ⟨pc1, top1, kept1, Changes.refl⟩
  obtain ⟨s2, path2, call, b1, b2⟩ := seedSite pt1 env1 r.tagArea (a1.trans keyArg)
    (a2.trans rootArg)
  have copied := call.mem
  rw [← copied] at call
  have w : Writer routine p sp 112#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide) (by decide)).result r.write
  have listed : below ∈ work ∧ ((112#64, 104) : Word × Nat) ∈ work := by simp
  have size (a : Word) : (argument s.mem a 32#64).length = 32 := by
    simp [argument]
  refine .code (path1.trans path2) ?_
  refine (r.opened done in0 listed.2 copied call).direct w inside listed ⟨s2, .refl, call, b1, b2⟩
    keyArea keyApart (done.argument (keyArea.2.clear in0))
    (by rw [tagPrefix_length, size]; decide) (by decide) fun s3 h3 => ?_
  refine h3.direct w inside listed (rootSite h3.toPoint (w.env.after h3.mem w.own) rfl rfl)
    rootArea rootApart (done.argument (rootArea.2.clear in0))
    (by rw [List.length_append, tagPrefix_length, size, size]; decide) (by decide)
    fun s4 h4 => ?_
  have to_ : (put (put (live s.regs cell) 18 (sp + 112#64)) 9 root) 8 = dst := r.destArg
  refine h4.deliver w inside listed r.dest (fillSite h4.toPoint (w.env.after h4.mem w.own) to_)
    (fun v hv env => finalSite hv env rfl to_) (by decide) fun s5 h5 digest => ?_
  replace held := held.after h5.mem (slots_clear r.dest (by decide) (by decide))
  obtain ⟨s6, path6, pc6, mem6, top6, res6, kept6⟩ := finish h5 (w.env.after h5.mem w.own) held rfl
    ⟨r.round, r.guard.1⟩ (r.guarded done in0 inside h5.mem) r.link to_ (by
      intro j _ no
      simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at no
      simp [put, live, no])
  refine .code path6 (.done (r.close done in0 inside (mem6 ▸ h5.mem) pc6 top6 kept6 res6 ?_))
  rw [mem6, digest, List.append_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.CoreTapTweak
