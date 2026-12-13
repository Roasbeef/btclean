import BtcLean.Impl.ISA.RV64.VerifyShapes

/-!
  # Core RV64 P2SH size dispatch

  The prevector stores a length of 23 directly or as 52 when
  its bytes are external. Only these two cases need a byte read.

  Checked claims:
  * The linked prologue saves the caller link and guard.
  * The raw length selects the inline, external or mismatch path.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.P2SH

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- The predicate's stack frame contains the guard and the saved link. -/
def Saved (r : Nat → Word) (m heap : Memory) (sp guard : Word) : Prop :=
  Framed m heap sp 32 ∧ readLE heap (sp + 8) 8 = readLE m guard 8 ∧
    readLE heap (sp + 24) 8 = r 1

/-- The predicate has allocated its frame and kept the other saved registers. -/
def Live (r regs : Nat → Word) (sp guard : Word) : Prop :=
  regs 2 = sp ∧ regs 15 = guard ∧
    ∀ j, j ∉ [2, 10, 13, 14, 15] → regs j = r j

/-- The conditional branches after loading the raw prevector length. -/
def route (base raw : Word) : Word :=
  if raw = 23 then base + 98 else if raw = 52 then base + 58 else base + 32

/-- The linked function accepts only raw lengths 23 and 52 for
further inspection. The two storage layouts take different branches. -/
theorem enter (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (safe : DisjointRead sp 32 base coreRV64IsPayToScriptHash.size)
    (write : Span p.writable sp 32) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 32)
    (cell : DataAccess p.readable (base + 0x6b1602#64) 8)
    (ptr : readLE m (base + 0x6b1602#64) 8 = guard)
    (valid : DataAccess p.readable guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = route base (((readLE m (r 10 + 28) 4).truncate 32).signExtend 64) ∧
      Live r t.regs sp guard ∧ t.regs 10 = r 10 ∧ Saved r m t.mem sp guard) := by
  have initial : Framed m m sp 32 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, ptr]
  refine ⟨cell, length, valid, ?_⟩
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i now frame
  let raw := (readLE m (r 10 + 28) 4).truncate 32 |>.signExtend 64
  by_cases external : (28 : Word).toNat < raw.toNat
  case' pos =>
    rw [ite_eq_left (by simpa [raw] using external)]
    rv_block now
    have ne : raw ≠ 23 := by intro eq; rw [eq] at external; contradiction
    rw [route, ite_eq_right ne]
    rcases eq_or_ne raw 52 with matchLen | matchLen
    all_goals
      first
      | rw [ite_eq_right (by simpa [raw] using matchLen), ite_eq_left matchLen]
      | rw [ite_eq_left (by simpa [raw] using matchLen), ite_eq_right matchLen]
  case' neg =>
    rw [ite_eq_right (by simpa [raw] using external)]
    rv_block now
    have ne : raw ≠ 52 := by intro eq; rw [eq] at external; contradiction
    rw [route, ite_eq_right ne]
    rcases eq_or_ne raw 23 with matchLen | matchLen
    all_goals
      first
      | rw [ite_eq_left (by simpa [raw] using matchLen), ite_eq_left matchLen]
      | rw [ite_eq_right (by simpa [raw] using matchLen), ite_eq_right matchLen]
  all_goals
    simp only [BitVec.add_zero]
    refine ⟨_, .refl, rfl, ⟨rfl, rfl, ?_⟩, rfl, frame, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      obtain ⟨a, _, c, d, e⟩ := hj
      simp [put_apply, a, c, d, e]
    · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight ..
    · exact Scan.read_eight ..

end BtcLean.Impl.ISA.RV64.Verify.P2SH
