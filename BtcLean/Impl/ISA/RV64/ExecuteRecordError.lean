import BtcLean.Impl.ISA.RV64.ExecuteRecordClear

/-!
  # The RV64 signature parser's error record

  Checked claims:
  * On either parse failure the caller reloads a zero record from
    its freshly cleared memory and returns the original error pair
    through x22 and x23.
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

/-- The fourteen register words of the base signature verifier encode
the engine, full and shortened signatures, key, locking script and hash
type on success. Failure returns an empty record. -/
def RecordWords (args : Nat → Word) (method : Word) (ok : Bool) (q : Nat → Word) : Prop :=
  let field := fun x : Word => if ok then x else 0
  q 10 = field (args 16) ∧ q 11 = field (args 13) ∧
  q 12 = field (args 14) ∧ q 13 = field (args 15) ∧
  q 14 = field (args 13) ∧ q 15 = field (args 14 + -1) ∧ q 16 = field (args 15) ∧
  q 17 = field (args 10) ∧ q 8 = field (args 11) ∧ q 9 = field (args 12) ∧
  q 18 = field 0x9000 ∧ q 19 = field 25 ∧ q 20 = field 25 ∧ q 21 = field method

/-- The enclosing parser returns the record and interface through
the saved constructor link, retaining its caller's thread pointer. -/
def RecordBack (m : Memory) (sp g : Word) (args : Nat → Word) (method : Word) (ok : Bool)
    (u : State) : Prop :=
  u.pc = btcdRV64NewBaseSigVerifierBase + 132 ∧ u.regs 2 = sp + 176 ∧
  u.regs 27 = g ∧ u.mem = m ∧ RecordWords args method ok u.regs ∧
  u.regs 22 = (if ok then 0 else btcdRV64ErrorStringITabBase) ∧
  u.regs 23 = (if ok then 0 else btcdRV64ECDSAParseErrorBase)

/-- The checked error block reloads the cleared words and returns
the non-nil interface intact through the constructor link. -/
theorem recordError
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64NewBaseSigVerifierBase + 132)
    (top : r 2 = sp)
    (tag : r 11 = btcdRV64ErrorStringITabBase) (obj : r 12 = btcdRV64ECDSAParseErrorBase)
    (empty : ∀ i, i < 14 → readLE m (sp + word (64 + 8 * i)) 8 = 0)
    (args : Nat → Word) (method : Word) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigVerifierBase + 416, r, m⟩
      (RecordBack m sp (r 27) args method false) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigVerifierBase
        btcdRV64ParseBaseSigVerifier.size) := Need.some.mpr ex
  unfold RecordBack
  rv_block mapped
  rw [top, saved]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
    by decide, rfl, trivial, trivial, ?_, tag, obj⟩
  all_goals first
    | exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
    | exact ⟨empty 0 (by decide), empty 1 (by decide), rfl, rfl, empty 4 (by decide), rfl, rfl,
        empty 7 (by decide), rfl, rfl, empty 10 (by decide), rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
