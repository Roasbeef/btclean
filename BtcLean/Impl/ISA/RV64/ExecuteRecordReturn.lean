import BtcLean.Impl.ISA.RV64.ExecuteRecordStore

/-!
  # The successful RV64 parseBaseSigVerifier return

  Checked claims:
  * The parser reloads its engine and slice fields and returns a
    fourteen-word record with a nil error through the saved link.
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

/-- The fourteen register words of a complete record for any script slice. -/
def RecordRegs (args : Nat → Word) (script size room method : Word) (q : Nat → Word) : Prop :=
  q 10 = args 16 ∧ q 11 = args 13 ∧ q 12 = args 14 ∧ q 13 = args 15 ∧
  q 14 = args 13 ∧ q 15 = args 14 + -1 ∧ q 16 = args 15 ∧
  q 17 = args 10 ∧ q 8 = args 11 ∧ q 9 = args 12 ∧
  q 18 = script ∧ q 19 = size ∧ q 20 = room ∧ q 21 = method

/-- The parser returns all fields of its initialized record with
a nil error, using the full signature header already in registers. -/
theorem recordReturnWith {args : Nat → Word} {text length space : Word}
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64NewBaseSigVerifierBase + 132)
    (top : r 2 = sp) (ptr : r 11 = args 13) (len : r 12 = args 14) (room : r 8 = args 15)
    (stored : m = recordFields heap sp args text length space (r 10)) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigVerifierBase + 316, r, m⟩
      (fun u => u.pc = btcdRV64NewBaseSigVerifierBase + 132 ∧ u.regs 2 = sp + 176 ∧
        u.regs 27 = r 27 ∧ u.mem = m ∧ RecordRegs args text length space (r 10) u.regs ∧
        u.regs 22 = 0 ∧ u.regs 23 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigVerifierBase
        btcdRV64ParseBaseSigVerifier.size) := Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩, by decide, rfl,
    trivial, trivial, ?_, trivial⟩
  all_goals try exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  obtain ⟨vm, _, _, _, sig, short, cap, key, keyLen, keyCap, script, size, space, _⟩ :=
    recordFields_words heap sp args text length space (r 10)
  rw [stored]
  exact ⟨vm, ptr, len, room, sig, short, cap, key, keyLen, keyCap, script, size, space, rfl⟩

/-- The same for the script of the fixed witness. -/
theorem recordReturn {args : Nat → Word}
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64NewBaseSigVerifierBase + 132)
    (top : r 2 = sp) (ptr : r 11 = args 13) (len : r 12 = args 14) (room : r 8 = args 15)
    (stored : m = recordStore heap sp args (r 10)) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigVerifierBase + 316, r, m⟩
      (RecordBack m sp (r 27) args (r 10) true) :=
  recordReturnWith mapped ex read aligned saved top ptr len room stored

end BtcLean.Impl.ISA.RV64.Execute
