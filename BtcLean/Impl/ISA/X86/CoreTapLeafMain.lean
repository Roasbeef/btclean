import BtcLean.Impl.ISA.X86.CoreTapClose
import BtcLean.Impl.ISA.X86.CoreTapLeafSites
import BtcLean.Impl.ISA.StackRest
import BtcLean.Script.Taproot.Hash

/-!
  # x86-64 ComputeTapleafHash

  Checked claims:
  * From its entry to its return the function computes the TapLeaf hash of
    the leaf version and the script.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapLeaf

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Taproot (tapLeafHash)
open Core.Bip341 (tagPrefix tagPrefix_length)
open CoreSha (library)
open CoreTap (slot)
open Eval.WitnessHash (below)
open BtcLean.Serialize
open Hasher
open ShaReply (argument)

set_option maxRecDepth 65536

variable {p : Permissions} {sp dst script len : Word} {s : State}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (16#64, 104)]

/-- One stored byte is read as an argument. -/
private theorem one {m : Memory} {a v : Word} (h : readLE m a 1 = (v.truncate 8).zeroExtend 64) :
    argument m a 1#64 = [UInt8.ofBitVec (v.truncate 8)] := by
  have : argument m a 1#64 = [UInt8.ofBitVec ((readLE m a 1).truncate 8)] := by
    simp [argument, readLE]
  rw [this, h]
  simp

/-- From its entry to its return, x86-64 ComputeTapleafHash computes the
TapLeaf hash of the version and the script. -/
theorem computeTapleafHash (r : CoreTap.Request routine "TapLeaf" tagged p sp s dst)
    (scriptArg : s.regs 2 = script) (lenArg : s.regs 1 = len)
    (area : Foreign routine p sp script len.toNat)
    (apart : DisjointRead dst 32 script len.toNat) :
    Served p (library p) (CoreTap.Reply routine sp s dst
      (tapLeafHash (UInt8.ofBitVec ((s.regs 6).truncate 8)) (argument s.mem script len))) s := by
  have env0 := r.env (by decide)
  obtain ⟨-, s1, path1, pc1, top1, kept1, tls1, a7, a6, a2, done, held, byte, words⟩ :=
    enter (f := s.flags) (fs := s.fsBase) env0.text r.room r.top r.guard r.tagArea
  rw [show (⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0, 168)] := by decide
  have inside : Within routine work := by decide
  have env1 := env0.within done in0
  have w : Writer routine p sp 16#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide)).result r.write
  have listed : below ∈ work ∧ ((16#64, 104) : Word × Nat) ∈ work := by simp
  have size : (argument s.mem script len).length = len.toNat := by simp [argument]
  have short : len.toNat + 4272 ≤ 2 ^ 64 := area.2.length_le (by decide) (by decide)
  have h1 : Stage routine sp s.fsBase s1.mem (ranges dst sp work) 16#64 (live s.regs sp) _
      155#64 s1 := ⟨⟨pc1, top1, kept1, tls1, path1.direction.trans r.direction, Changes.refl⟩,
    r.seeded done in0 words⟩
  refine .code path1 ?_
  refine h1.write w (input := [UInt8.ofBitVec ((s.regs 6).truncate 8)])
    (versionSite h1.toPoint env1 a7 a6 a2) Changes.refl (ts := []) (by simp)
    (by simp [Clear]) (one byte) (env1.load _ _ (by decide))
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide))
    (by rw [tagPrefix_length, List.length_singleton]; decide) (by decide) fun s2 h2 _ => ?_
  have len2 : (tagPrefix "TapLeaf" ++ [UInt8.ofBitVec ((s.regs 6).truncate 8)]).length = 65 := by
    rw [List.length_append, tagPrefix_length]
    rfl
  refine h2.count w (countSite h2.toPoint (w.env.after h2.mem w.own) rfl lenArg)
    (by rw [len2]; decide) (by decide) fun s3 h3 => ?_
  have coded := CompactSize.encode_length_le (UInt64.ofBitVec len)
  refine h3.direct w inside listed
    (scriptSite h3.toPoint (w.env.after h3.mem w.own) rfl lenArg scriptArg) area apart
    (done.argument (area.2.clear in0))
    (by rw [List.length_append, len2, size]; omega) (by decide) fun s4 h4 => ?_
  refine h4.deliver w inside listed r.dest
    (finalSite h4.toPoint (w.env.after h4.mem w.own) rfl r.destArg r.write) (by decide)
    fun s5 h5 digest => ?_
  replace held := held.changes h5.mem (lo := 120#64) (n := 48)
    (slot r.dest _ _ (by decide) (by decide)) (by simp [saved])
  obtain ⟨-, s6, path6, site, mem6, res⟩ := finish h5 (w.env.after h5.mem w.own) r.room held
    r.guard.1 (r.guarded done in0 inside h5.mem)
    (r.linked done h5.mem (by decide) (by decide)) r.link r.destArg ⟨rfl, rfl⟩
  refine .code path6 (.done (r.close done in0 inside (mem6 ▸ h5.mem) ?_ res ?_))
  · rw [BitVec.add_assoc]; exact site
  have count : UInt64.ofNat (argument s.mem script len).length = UInt64.ofBitVec len := by
    rw [size]
    apply UInt64.toBitVec_inj.mp
    simp [UInt64.ofNat]
  rw [mem6, digest, tapLeafHash, count]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

end BtcLean.Impl.ISA.X86.CoreTapLeaf
