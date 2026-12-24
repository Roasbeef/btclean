import BtcLean.Impl.ISA.X86.CheckSigDeleteReserve
import BtcLean.Impl.ISA.X86.PieceTactic

/-!
  # Moving a deletion result to the heap on x86-64

  When the inline result is full, its bytes move to a new block. The
  compiled copy has a separate shape for each length.

  Checked claims:
  * The block receives every byte of the inline result.
  * Only the start of the block changes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs obj a : Word} {n k c : Nat}

/-- From the return of malloc every byte of the object reaches the block. -/
private def Moved (p : Permissions) (m : Memory) (r : Nat → Word) (f : Flags) (fs obj a : Word)
    (k n c : Nat) : Prop :=
  CheckedArrives p ⟨delete + 698, r, f, m, fs⟩ (fun t => t.pc = delete + 759 ∧ t.fsBase = fs ∧
    (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.regs 2 = a ∧ t.regs 0 = word k ∧
    t.regs 1 = word c ∧ t.regs 10 = word n ∧ PieceCopy m t.mem a obj k fun _ => True)

/-- The conditions for the copy. -/
private structure Ready (p : Permissions) (m : Memory) (r : Nat → Word) (sp obj a : Word)
    (k n c : Nat) : Prop where
  code : Linked p m
  top : r 4 = sp
  block : r 0 = a
  source : sp + 80#64 = obj
  want : readLE m sp 4 = word c
  many : readLE m (sp + 32#64) 4 = word n
  length : readLE m (sp + 8#64) 4 = word k
  lowc : c < 2 ^ 32
  lown : n < 2 ^ 32
  nonzero : a ≠ 0
  read : UserSpan p.readable obj k
  stack : UserSpan p.readable sp 80
  write : UserSpan p.writable a k
  apart : DisjointRead a k obj k
  off : DisjointRead a k (sp + 8#64) 4

/-- The spilled length survives the copy. -/
private theorem spilled {heap : Memory} {v : Word} {w : Nat} (off : DisjointRead a k (sp + 8#64) 4)
    (o : Word) (fit : o.toNat + w ≤ k) :
    readLE (storeLE w heap (a + o) v) (sp + 8#64) 4 = readLE heap (sp + 8#64) 4 := by
  have := off.storeField o.toNat w fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact this.read_store heap v

/-- So it does after a store at the start. -/
private theorem spilledTop {heap : Memory} {v : Word} {w : Nat}
    (off : DisjointRead a k (sp + 8#64) 4) (fit : w ≤ k) :
    readLE (storeLE w heap a v) (sp + 8#64) 4 = readLE heap (sp + 8#64) 4 := by
  simpa using spilled (heap := heap) (v := v) off 0 (by simpa using fit)

/-- Run the copy for one constant length. -/
local macro "run_copy" : tactic => `(tactic| (
  intro ⟨code, top, block, source, want, many, length, lowc, lown, nonzero, read, stack, write,
    apart, off⟩
  have ex := (code .delete).2
  replace code := (code .delete).1
  simp only [Code.base, Code.image] at code ex
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have lowc := Counts.low lowc
  have lown := Counts.low lown
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] at lowc lown
  have at80 (o : Word) : sp + (80#64 + o) = obj + o := by rw [← BitVec.add_assoc, source]
  unfold Moved
  simp only [word, BitVec.reduceOfNat] at length
  repeat first
    | refine ⟨?_, _, .refl, ?pc, ?_, ?_, ?_⟩
      case pc => with_reducible rfl
      · dsimp only; decide
      · rfl
      · simp [calleeSaved, put_apply]
      · exact ⟨rfl, rfl, by simp [put_apply], by simp [put_apply], by piece_moves apart⟩
    | (x86_block code 759
       simp (disch := decide) only [top, block, live, source, at80, want, many, length, lowc, lown,
        spilled off, spilledTop off,
        BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceToNat, Nat.reduceLT,
        BitVec.reduceAnd, BitVec.reduceNeg, BitVec.reduceBEq, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, BitVec.reduceOfInt,
        BitVec.ofNat_eq_ofNat, BitVec.zero_add, BitVec.add_zero, decide_true, decide_false,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, readLE_half]
       repeat first
        | with_reducible refine piece_next code ex write _ (by decide) fun code => ?_
        | with_reducible refine piece_first code ex write (by decide) fun code => ?_
        | with_reducible refine And.intro (UserSpan.at_ read _ _ (by decide)) ?_
        | with_reducible refine And.intro (UserSpan.head read _ (by decide)) ?_
        | with_reducible refine And.intro (UserSpan.at_ stack _ _ (by decide)) ?_
        | with_reducible refine And.intro (UserSpan.head stack _ (by decide)) ?_)))

private theorem moved3 (lt : k < 3) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved6 (le : 3 ≤ k) (lt : k < 6) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved9 (le : 6 ≤ k) (lt : k < 9) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved12 (le : 9 ≤ k) (lt : k < 12) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved15 (le : 12 ≤ k) (lt : k < 15) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved18 (le : 15 ≤ k) (lt : k < 18) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved21 (le : 18 ≤ k) (lt : k < 21) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved24 (le : 21 ≤ k) (lt : k < 24) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved27 (le : 24 ≤ k) (lt : k < 27) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

private theorem moved29 (le : 27 ≤ k) (lt : k < 29) :
    Ready p m r sp obj a k n c → Moved p m r f fs obj a k n c := by
  interval_cases k <;> run_copy

/-- After malloc the inline result moves to the new block. -/
theorem deletePieces (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (block : r 0 = a) (want : readLE m sp 4 = word c) (many : readLE m (sp + 32#64) 4 = word n)
    (length : readLE m (sp + 8#64) 4 = word k) (short : k ≤ 28) (lowc : c < 2 ^ 32)
    (lown : n < 2 ^ 32) (nonzero : a ≠ 0) (write : UserSpan p.writable a k)
    (apart : DisjointRead a k (sp + 80#64) k) (off : DisjointRead a k (sp + 8#64) 4) :
    CheckedArrives p ⟨delete + 698, r, f, m, fs⟩ (fun t => t.pc = delete + 759 ∧ t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.regs 2 = a ∧ t.regs 0 = word k ∧
      t.regs 1 = word c ∧ t.regs 10 = word n ∧
      PieceCopy m t.mem a (sp + 80#64) k fun _ => True) := by
  have ready : Ready p m r sp (sp + 80#64) a k n c :=
    ⟨linked, top, block, rfl, want, many, length, lowc, lown, nonzero,
      (room.load 80#64 32 (by decide)).head k (by omega), room.loadTop 80 (by decide), write, apart,
      off⟩
  by_cases h3 : k < 3
  · exact moved3 h3 ready
  by_cases h6 : k < 6
  · exact moved6 (by omega) h6 ready
  by_cases h9 : k < 9
  · exact moved9 (by omega) h9 ready
  by_cases h12 : k < 12
  · exact moved12 (by omega) h12 ready
  by_cases h15 : k < 15
  · exact moved15 (by omega) h15 ready
  by_cases h18 : k < 18
  · exact moved18 (by omega) h18 ready
  by_cases h21 : k < 21
  · exact moved21 (by omega) h21 ready
  by_cases h24 : k < 24
  · exact moved24 (by omega) h24 ready
  by_cases h27 : k < 27
  · exact moved27 (by omega) h27 ready
  exact moved29 (by omega) (by omega) ready

end BtcLean.Impl.ISA.X86.CheckSig
