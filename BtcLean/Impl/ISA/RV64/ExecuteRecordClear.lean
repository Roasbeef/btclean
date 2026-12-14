import BtcLean.Impl.ISA.RV64.ExecuteParseSelect
import BtcLean.Impl.ISA.RV64.ExecuteParserSaved

/-!
  # The two RV64 result initialization blocks

  Checked claims:
  * The success and error paths each clear fourteen words in the
    parser's local record before the selected path continues.
  * Both paths retain the arguments needed for that path.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- All fourteen slots of a freshly cleared local record read as zero. -/
theorem clearRecord_word (m : Memory) (sp : Word) (i : Nat) (hi : i < 14) :
    readLE (clearReceiver m sp 14) (sp + word (64 + 8 * i)) 8 = 0 := by
  suffices ∀ n, i < n → n ≤ 14 →
      readLE (clearReceiver m sp n) (sp + word (64 + 8 * i)) 8 = 0 from
    this 14 hi le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro bound top
    rw [clearReceiver]
    by_cases last : i = n
    · rw [last, Scan.read_eight]
    have gap : DisjointRead (sp + word (64 + 8 * n)) 8 (sp + word (64 + 8 * i)) 8 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [gap.read_store, ih (by omega) (by omega)]

set_option maxHeartbeats 1800000 in
-- The two linked regions each contain fourteen stores.
/-- Each result path zeros the local record, using x26 on success
and x5 on failure. All other registers are unchanged. -/
theorem clearRecord
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (safe : DisjointRead sp 240 btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (write : Span p.writable sp 240) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (ok : Bool) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + (if ok then 220 else 356), r, m⟩
      (fun u => u.pc = btcdRV64ParseBaseSigVerifierBase + (if ok then 280 else 416) ∧
        u.mem = clearReceiver m sp 14 ∧ ∀ j, j ≠ (if ok then 26 else 5) → u.regs j = r j) := by
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    iterate 14
      rv_block mapped
      simp only [top, BitVec.reduceAdd, store64]
      apply frameStore mapped safe write aligned (by decide) (by decide)
      intro mapped
    refine ⟨_, .refl, rfl, rfl, ?_⟩
    intro j hj
    simp only [put_apply, ite_eq_right hj, ite_self]

end BtcLean.Impl.ISA.RV64.Execute
