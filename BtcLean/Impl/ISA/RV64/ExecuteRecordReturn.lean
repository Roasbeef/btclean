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

/-- The parser returns all fields of its initialized record with
a nil error, using the full signature header already in registers. -/
theorem recordReturn {args : Nat → Word}
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64NewBaseSigVerifierBase + 132)
    (top : r 2 = sp) (ptr : r 11 = args 13) (len : r 12 = args 14) (room : r 8 = args 15)
    (stored : m = recordStore heap sp args (r 10)) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigVerifierBase + 316, r, m⟩
      (RecordBack m sp (r 27) args (r 10) true) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigVerifierBase
        btcdRV64ParseBaseSigVerifier.size) := Need.some.mpr ex
  unfold RecordBack
  rv_block mapped
  rw [top, saved]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩, by decide, rfl,
    trivial, trivial, ?_, trivial⟩
  all_goals try exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  obtain ⟨vm, _, _, _, sig, short, cap, key, keyLen, keyCap, script, size, space, _⟩ :=
    recordStore_words heap sp args (r 10)
  rw [stored]
  exact ⟨vm, ptr, len, room, sig, short, cap, key, keyLen, keyCap, script, size, space, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
