import BtcLean.Impl.ISA.Core.ShaWords
import BtcLean.Impl.ISA.X86.GoBlock.Rounds
import BtcLean.Impl.ISA.X86.GoSha256.BlockStage

/-!
  # The rounds of btcd's SHA-256 block function on x86-64

  Checked claims:

  * `leads_pass`: the working variables after the last round and the old
    chaining words have the sums of the compression function in
    `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (block block_size message_word rounds slice slice_length)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.GoBlock
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

private theorem last_pc : last.pc = 0x91b5b1 := by decide +kernel

/-- The old words two to eight are in the frame. -/
def oldSlot (k : Nat) : Nat := 0x128 - 4 * k

/-- 64 bytes are one block. -/
private theorem rounds_one (s : Array UInt32) (m : Memory) (src : Word) :
    rounds s (slice m src 64) =
      BtcLean.Sha256.compress s (block (BtcLean.Sha256.toWords (slice m src 64).toArray) 0) := by
  rw [rounds, slice_length]
  rfl

private theorem rows_hold (data : BlockData p m) (A : Assignment)
    {j : Nat} (inside : 8 * j < 256) :
    (nth Cells.unknown j (pairs (fun i => .const BtcLean.Sha256.roundConstants[i]!.toNat) 0
      32)).Holds setting.table A
        (readLE ((Shape.mk 0 constantsBase 256 1 false).view A m) (BitVec.ofNat 64 (8 * j)) 8) := by
  have base : (Shape.mk 0 constantsBase 256 1 false).start A = constants.1 := by
    rw [Shape.start, A.origin]
    exact BitVec.zero_add _
  rw [Shape.read_view (by simp at inside ⊢; omega), base]
  refine (pairs_holds (f := fun i => .const BtcLean.Sha256.roundConstants[i]!.toNat) (first := 0)
    (count := 32)).mpr (fun k small => ?_) j (by omega)
  rw [data.tableValue k (by omega), Nat.zero_add]
  simp [Assignment.den, Expr.den, Expr.const, Bits.den]

/-- The rounds of one block. -/
theorem leads_pass (data : BlockData p m)
    (frame : Owned (reads p) (writes p) 1 (r 4, 336)) (chunk : Shown (reads p) 1 (r 3, 64))
    (gap : Apart (r 4, 336) (r 3, 64)) (fixed : Apart (r 4, 336) constants)
    {s : Array UInt32} (size : s.size = 8)
    (words : ∀ k < 8, (r (word k)).truncate 32 = s[k]!.toBitVec) :
    Leads p lib ⟨0x91b62b#64, r, f, m, fs⟩ fun w => w.pc = 0x91b5b1#64 ∧ w.fsBase = fs ∧
      Changes [(r 4, 336)] m w.mem ∧ Keeps keptRegs w.regs r ∧
      (w.regs 15).truncate 32 = s[0]!.toBitVec ∧
      (∀ k, 1 ≤ k → k < 8 →
        (readLE w.mem (r 4 + BitVec.ofNat 64 (oldSlot k)) 4).truncate 32 = s[k]!.toBitVec) ∧
      ∀ k < 8, (rounds s (slice m (r 3) 64))[k]!.toBitVec =
        s[k]!.toBitVec + (w.regs (word k)).truncate 32 := by
  have call : PassCall run p ⟨0x91b62b#64, r, f, m, fs⟩ := by
    refine ⟨rfl, data.code, frame, chunk, gap, fun s mem => ?_, fun A i s at_ j inside => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl, rfl, data.table.2, fixed⟩
    · match i, at_ with
      | 0, at_ =>
        obtain rfl : Shape.mk 0 constantsBase 256 1 false = s := by simpa [run, tables] using at_
        exact rows_hold data A inside
      | i + 1, at_ => simp [run, tables] at at_
  have same (k : Nat) (lt : k < 8) : nth 0 k run.words = word k := by
    interval_cases k <;> rfl
  refine call.leads.mono fun w ⟨pc, seg, changes, kept, ends⟩ => ?_
  have old (k : Nat) (lt : k < 8) :
      (nth (.reg 0) k run.olds).Kept w s[k]!.toBitVec := by
    rw [← words k lt, ← same k lt]
    exact (ends k lt).1
  refine ⟨pc.trans (by rw [show run.last.pc = _ from last_pc]), seg, changes, kept,
    old 0 (by decide), fun k one lt => ?_, fun k lt => ?_⟩
  · have := old k lt
    rw [← show w.regs 4 = r 4 from kept 4 (by decide)]
    interval_cases k <;> exact this
  · have hs : Words setting.table (assignment run ⟨0x91b62b#64, r, f, m, fs⟩) s (names 1 8) := by
      refine names_words run.opens (by decide) (by decide) (by decide) size fun j lt => ?_
      change ite _ _ _ = _
      rw [ite_eq_left (by change 1 + j ≤ 8; omega), Nat.add_sub_cancel_left, same j lt]
      exact words j lt
    have hb : Words setting.table (assignment run ⟨0x91b62b#64, r, f, m, fs⟩)
        (block (BtcLean.Sha256.toWords (slice m (r 3) 64).toArray) 0) (names 9 16) := by
      refine names_words run.opens (by decide) (by decide) (by decide) (block_size _ _)
        fun j lt => ?_
      change ite _ _ _ = _
      rw [ite_eq_right (by change ¬9 + j ≤ 8; omega)]
      refine Eq.trans ?_ (message_word m (r 3) 64#64 (b := 0) lt (by decide)).symm
      change reverse ((readLE m (r 3 + BitVec.ofNat 64 (4 * (9 + j - 9))) 4).truncate 32) = _
      rw [Nat.add_sub_cancel_left, Nat.mul_zero, Nat.zero_add]
    have new := (Sha256.compress_run run.ready hs hb news_eq).den k
    rw [rounds_one]
    refine (new.symm.trans (ends k lt).2).trans ?_
    rw [same k lt]
    exact congrArg (· + _) (words k lt)

end BtcLean.Impl.ISA.X86.GoSha256
