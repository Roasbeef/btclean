import BtcLean.Impl.ISA.RV64.CoreTapClose
import BtcLean.Impl.ISA.RV64.CoreTapLeafSites
import BtcLean.Impl.ISA.StackRest
import BtcLean.Script.Taproot.Hash

/-!
  # RV64 ComputeTapleafHash

  Checked claims:
  * From its entry to its return the function computes the TapLeaf hash of
    the leaf version and the script.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapLeaf

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Script.Taproot (tapLeafHash)
open Core.Sha (seeded)
open Core.Bip341 (tagPrefix tagPrefix_length)
open CoreSha (library)
open CoreTap (slot slots_clear)
open Eval.WitnessHash (below)
open BtcLean.Serialize
open Hasher
open ShaReply (argument)
open StackBlock (spots spotStore clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell dst script len : Word} {s : State}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (31#64, 1), (32#64, 104)]

/-- The stored byte is the low byte of the register. -/
private theorem one (m : Memory) (a v : Word) :
    argument (storeLE 1 m a v) a 1#64 = [UInt8.ofBitVec (v.truncate 8)] := by
  simp [argument, storeLE, Tokenizer.word]

/-- From its entry to its return, RV64 ComputeTapleafHash computes the
TapLeaf hash of the version and the script. -/
theorem computeTapleafHash (r : CoreTap.Request routine "TapLeaf" tagged p sp cell s dst)
    (scriptArg : s.regs 12 = script) (lenArg : s.regs 13 = len)
    (area : Foreign routine p sp script len.toNat)
    (apart : DisjointRead dst 32 script len.toNat) :
    Served p (library p) (CoreTap.Reply routine sp s dst
      (tapLeafHash (UInt8.ofBitVec ((s.regs 11).truncate 8)) (argument s.mem script len))) s := by
  obtain ⟨s1, path1, pc1, mem1, top1, kept1, a6⟩ :=
    enter r.env r.top r.got r.gotEntry r.guard r.round
  rw [show (⟨here, s.regs, s.mem⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0#64, 192)] := by decide
  have inside : Within routine work := by decide
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have held := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  have pointer := framed_script s.mem sp (readLE s.mem cell 8) s.regs
  rw [← mem1] at done held pointer
  have env1 := r.env.within done in0
  have pt1 : Point routine sp s1.mem [] (live s.regs sp cell) 38#64 s1 :=
    ⟨pc1, top1, kept1, Changes.refl⟩
  obtain ⟨s2, path2, call, b1, b2⟩ := seedSite pt1 env1 r.tagArea rfl
  have copied := call.mem
  rw [← copied] at call
  have w : Writer routine p sp 32#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide) (by decide)).result r.write
  have listed : below ∈ work ∧ ((32#64, 104) : Word × Nat) ∈ work := by simp
  have size : (argument s.mem script len).length = len.toNat := by simp [argument]
  have short : len.toNat + 4288 ≤ 2 ^ 64 := area.2.length_le (by decide) (by decide)
  obtain ⟨grown, prior⟩ := r.seeded done in0 listed.2
  have byte := spotStore (sp := sp) (o := 31#64) (n := 1) (r := (31#64, 1)) (os := [(31#64, 1)])
    (by simp) (by decide) (seeded s1.mem sp 32#64 tagged) (s1.regs 16)
  rw [← copied] at byte
  have first := call.stage (grown.trans (byte.mono (by simp [spots])))
    (prior.changes byte (clearSpot sp (32#64) 104 (by decide)))
  refine .code (path1.trans path2) ?_
  refine first.write w (input := [UInt8.ofBitVec ((s1.regs 16).truncate 8)])
    ⟨s2, .refl, call, b1, b2⟩ Changes.refl (ts := []) (by simp)
    (by simp [Clear]) (by rw [copied]; exact one _ _ _) (r.env.load _ _ (by decide))
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide))
    (by rw [tagPrefix_length, List.length_singleton]; decide) (by decide) fun s3 h3 _ => ?_
  have len3 : (tagPrefix "TapLeaf" ++ [UInt8.ofBitVec ((s1.regs 16).truncate 8)]).length = 65 := by
    rw [List.length_append, tagPrefix_length]
    rfl
  refine h3.count w (countSite h3.toPoint (w.env.after h3.mem w.own) rfl lenArg)
    (by rw [len3]; decide) (by decide) fun s4 h4 => ?_
  have table4 := (h4.mem.read (slot r.dest (0#64) (by decide) (by decide))).trans pointer
  have coded := CompactSize.encode_length_le (UInt64.ofBitVec len)
  refine h4.direct w inside listed (scriptSite h4.toPoint (w.env.after h4.mem w.own) rfl lenArg
    (table4.trans scriptArg)) area apart (done.argument (area.2.clear in0))
    (by rw [List.length_append, len3, size]; omega) (by decide) fun s5 h5 => ?_
  have to_ : live s.regs sp cell 9 = dst := r.destArg
  refine h5.deliver w inside listed r.dest (fillSite h5.toPoint (w.env.after h5.mem w.own) to_)
    (fun v hv env => finalSite hv env rfl to_) (by decide) fun s6 h6 digest => ?_
  replace held := held.after h6.mem (slots_clear r.dest (by decide) (by decide))
  obtain ⟨s7, path7, pc7, mem7, top7, res7, kept7⟩ := finish h6 (w.env.after h6.mem w.own) held rfl
    ⟨r.round, r.guard.1⟩ (r.guarded done in0 inside h6.mem) r.link to_ (by
      intro j _ no
      simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at no
      simp [live, no])
  refine .code path7 (.done (r.close done in0 inside (mem7 ▸ h6.mem) pc7 top7 kept7 res7 ?_))
  have count : UInt64.ofNat (argument s.mem script len).length = UInt64.ofBitVec len := by
    rw [size]
    apply UInt64.toBitVec_inj.mp
    simp [UInt64.ofNat]
  rw [mem7, digest, tapLeafHash, count, a6]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

end BtcLean.Impl.ISA.RV64.CoreTapLeaf
