import BtcLean.Impl.ISA.RV64.ExecuteParseBranch

/-!
  # The two RV64 linked parse-error returns

  Checked claims:
  * The failed key and failed signature paths each load the actual
    interface and return through the saved caller link.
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

/-- The caller receives the original hash method and nil on success.
On failure the two interface words distinguish the error even when
the original hash method was zero. -/
def ParseRegisters (m : Memory) (sp g : Word) (ok : Bool) (method : UInt8) (t : State) : Prop :=
  t.pc = btcdRV64ParseBaseSigVerifierBase + 134 ∧ t.regs 2 = sp + 80 ∧
  t.regs 27 = g ∧ t.mem = m ∧
  t.regs 10 = (if ok then method.toBitVec.zeroExtend 64 else 0) ∧
  t.regs 11 = (if ok then 0 else btcdRV64ErrorStringITabBase) ∧
  t.regs 12 = (if ok then 0 else btcdRV64ECDSAParseErrorBase)

/-- Both linked error blocks load the file-backed interface and
return it to the enclosing signature parser. -/
theorem parseError {off : Word} (site : off = 294 ∨ off = 320)
    (mapped : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64ParseBaseSigVerifierBase + 134)
    (first : DataAccess p.readable btcdRV64ErrECDSAParseBase 8)
    (second : DataAccess p.readable (btcdRV64ErrECDSAParseBase + 8) 8)
    (tag : readLE m btcdRV64ErrECDSAParseBase 8 = btcdRV64ErrorStringITabBase)
    (obj : readLE m (btcdRV64ErrECDSAParseBase + 8) 8 = btcdRV64ECDSAParseErrorBase)
    (method : UInt8) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigAndPubkeyBase + off, r, m⟩
      (ParseRegisters m sp (r 27) false method) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigAndPubkeyBase
        btcdRV64ParseBaseSigAndPubkey.size) := Need.some.mpr ex
  unfold ParseRegisters
  rcases site with rfl | rfl
  all_goals
    rv_block mapped
    rw [top, saved]
    exact ⟨first, second, ⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
      by decide, rfl, trivial, trivial, trivial, tag, obj⟩

end BtcLean.Impl.ISA.RV64.Execute
