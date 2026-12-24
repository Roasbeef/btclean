import BtcLean.Impl.ISA.RV64.ExecuteParseError

/-!
  # The signature answer in the RV64 value parser

  Checked claims:
  * The low-byte test selects either the linked parse error or
    the original method with a nil error, followed by a checked return.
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

private theorem methodWord (heap : Memory) (ptr : Word) :
    ((readLE heap ptr 4).truncate 32).zeroExtend 64 = readLE heap ptr 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [readLE]

/-- A failed signature parse returns the linked error. On success the
value parser reloads the unsigned method and returns a nil interface. Only
the low byte of the result register counts. -/
theorem parseResultWith
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64ParseBaseSigVerifierBase + 134)
    (first : DataAccess p.readable btcdRV64ErrECDSAParseBase 8)
    (second : DataAccess p.readable (btcdRV64ErrECDSAParseBase + 8) 8)
    (tag : readLE m btcdRV64ErrECDSAParseBase 8 = btcdRV64ErrorStringITabBase)
    (obj : readLE m (btcdRV64ErrECDSAParseBase + 8) 8 = btcdRV64ECDSAParseErrorBase)
    (method : UInt8)
    (value : (readLE m (sp + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32)
    (ok : Bool) (bit : r 10 &&& 0xff = if ok then 1 else 0) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigAndPubkeyBase + 270, r, m⟩
      (ParseRegisters m sp (r 27) ok method) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigAndPubkeyBase
        btcdRV64ParseBaseSigAndPubkey.size) := Need.some.mpr ex
  rv_block mapped
  rw [bit]
  cases ok
  · rw [ite_eq_left (by decide)]
    exact parseError (r := put r 5 0) (.inl rfl) mapped ex top read aligned saved
      first second tag obj method
  rw [ite_eq_right (by decide)]
  unfold ParseRegisters
  rv_block mapped
  rw [top, saved]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩, by decide, rfl, ?_⟩
  refine ⟨trivial, trivial, ?_, trivial⟩
  rw [← methodWord, value]
  exact BitVec.setWidth_setWidth (by decide)

/-- The same when the whole result register holds the result. -/
theorem parseResult
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64ParseBaseSigVerifierBase + 134)
    (first : DataAccess p.readable btcdRV64ErrECDSAParseBase 8)
    (second : DataAccess p.readable (btcdRV64ErrECDSAParseBase + 8) 8)
    (tag : readLE m btcdRV64ErrECDSAParseBase 8 = btcdRV64ErrorStringITabBase)
    (obj : readLE m (btcdRV64ErrECDSAParseBase + 8) 8 = btcdRV64ECDSAParseErrorBase)
    (method : UInt8)
    (value : (readLE m (sp + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32)
    (ok : Bool) (bit : r 10 = if ok then 1 else 0) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigAndPubkeyBase + 270, r, m⟩
      (ParseRegisters m sp (r 27) ok method) :=
  parseResultWith mapped ex top read aligned saved first second tag obj method value ok
    (by rw [bit]; cases ok <;> decide)

end BtcLean.Impl.ISA.RV64.Execute
