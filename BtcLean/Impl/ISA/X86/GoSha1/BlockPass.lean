import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.X86.GoBlock.Rounds
import BtcLean.Impl.ISA.X86.GoSha1.BlockRun
import BtcLean.Impl.ISA.X86.GoSha1.BlockStage

/-!
  # The rounds of btcd's SHA-1 block function on x86-64

  Checked claims:

  * `leads_pass`: the working variables after the last round and the old
    chaining words have the sums of the compression function in
    `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (block block_size block_word order_order)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.GoBlock
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

private theorem last_pc : last.pc = 0x598c62 := by decide +kernel

/-- The rounds of one block. -/
theorem leads_pass (code : blockCode.Loaded (user p) m)
    (frame : Owned (reads p) (writes p) 1 (r 4, 112)) (chunk : Shown (reads p) 1 (r 3, 64))
    (gap : Apart (r 4, 112) (r 3, 64)) {s : Array UInt32} (size : s.size = 5)
    (words : ∀ k < 5, (r (word k)).truncate 32 = s[k]!.toBitVec) :
    Leads p lib ⟨0x598caa#64, r, f, m, fs⟩ fun w => w.pc = 0x598c62#64 ∧ w.fsBase = fs ∧
      Changes [(r 4, 112)] m w.mem ∧ Keeps keptRegs w.regs r ∧
      (∀ k < 4, (w.regs (nth 0 k [13, 15, 12, 11])).truncate 32 = s[k]!.toBitVec) ∧
      (readLE w.mem (r 4 + 64#64) 4).truncate 32 = s[4]!.toBitVec ∧
      ∀ k < 5, (ShortHash.sha1.rounds s (slice m (r 3) 64))[k]!.toBitVec =
        s[k]!.toBitVec + (w.regs (word k)).truncate 32 := by
  have call : PassCall run p ⟨0x598caa#64, r, f, m, fs⟩ :=
    ⟨rfl, code, frame, chunk, gap, fun _ mem => absurd mem List.not_mem_nil,
      fun _ _ _ at_ => by simp [run] at at_⟩
  have same (k : Nat) (lt : k < 5) : nth 0 k run.words = word k := by
    interval_cases k <;> rfl
  refine call.leads.mono fun w ⟨pc, seg, changes, kept, ends⟩ => ?_
  have old (k : Nat) (lt : k < 5) :
      (nth (.reg 0) k run.olds).Kept w s[k]!.toBitVec := by
    rw [← words k lt, ← same k lt]
    exact (ends k lt).1
  refine ⟨pc.trans (by rw [show run.last.pc = _ from last_pc]), seg, changes, kept, fun k lt => ?_,
    ?_, fun k lt => ?_⟩
  · have := old k (by omega)
    interval_cases k <;> exact this
  · have := old 4 (by decide)
    change (readLE w.mem (w.regs 4 + 64#64) 4).truncate 32 = _ at this
    rwa [show w.regs 4 = r 4 from kept 4 (by decide)] at this
  · have hs : Words setting.table (assignment run ⟨0x598caa#64, r, f, m, fs⟩) s (names 1 5) := by
      refine names_words run.opens (by decide) (by decide) (by decide) size fun j lt => ?_
      change ite _ _ _ = _
      rw [ite_eq_left (by change 1 + j ≤ 5; omega), Nat.add_sub_cancel_left, same j lt]
      exact words j lt
    have hb : Words setting.table (assignment run ⟨0x598caa#64, r, f, m, fs⟩)
        (block (ShortHash.sha1.words (slice m (r 3) 64)) 0) (names 6 16) := by
      refine names_words run.opens (by decide) (by decide) (by decide) (block_size _ _)
        fun j lt => ?_
      change ite _ _ _ = _
      rw [ite_eq_right (by change ¬6 + j ≤ 5; omega), block_word _ _ _ (by omega)]
      change reverse ((readLE m (r 3 + BitVec.ofNat 64 (4 * (6 + j - 6))) 4).truncate 32) = _
      rw [Nat.add_sub_cancel_left]
      rfl
    have new := (Sha1.compress_run run.ready hs hb news_eq).den k
    rw [Core.ShortHash.rounds_one]
    refine (new.symm.trans (ends k lt).2).trans ?_
    rw [same k lt]
    exact congrArg (· + _) (words k lt)

end BtcLean.Impl.ISA.X86.GoSha1
