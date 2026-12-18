import SailExecuteKeyVerifyRun

/-!
  # Observing a returned btcd error in RV64 memory

  Compare the return site, restored registers and the two words
  of the error interface. Follow the actual string header to
  compare the full message.

  Checked claims:
  * The returned object determines the observed failure.
  * The two views agree without identifying entire guest memories.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old)
open Tokenizer (stringBytes)

set_option maxRecDepth 65536

variable {s t : State} {verdict : Bool}

/-- Public register and memory observations of a returned btcd
error, read independently of the caller's initial memory layout. -/
structure ErrorObservation where
  /-- The actual return PC. -/
  pc : Word
  /-- The caller's restored stack pointer. -/
  stack : Word
  /-- The restored goroutine register. -/
  thread : Word
  /-- The returned interface table pointer. -/
  table : Word
  /-- The returned interface object pointer. -/
  object : Word
  /-- The observed nil-interface test. -/
  verdict : Bool
  /-- The error code read from the returned object. -/
  code : Word
  /-- The description address read from the object. -/
  pointer : Word
  /-- The description size read from the object. -/
  length : Word
  /-- The exact bytes at that address and size. -/
  bytes : List (BitVec 8)

/-- Follow the caller's actual interface pointer, then read the
message through its own returned address and length. -/
def errorObservation (s : State) : ErrorObservation :=
  let object := s.regs 11
  let ptr := readLE s.mem (object + 8) 8
  let len := readLE s.mem (object + 16) 8
  ⟨s.pc, s.regs 2, s.regs 27, s.regs 10, object, s.regs 10 == 0, readLE s.mem object 8,
    ptr, len, stringBytes s.mem ptr len.toNat⟩

/-- The fields of the public error determine the entire observable
return, including every byte reached through the object pointer. -/
theorem ErrorView.reads (view : ErrorView s verdict) :
    errorObservation s =
      ⟨0x5000, old + 200, 0x6000, btcdRV64ErrorITabBase, EngineWitness.window 5, verdict,
        21, EngineWitness.window 6, 21, VerifyMessage.bytes⟩ := by
  obtain ⟨pc, sp, tp, tab, obj, nil, _, ⟨code, ptr, len⟩, bytes⟩ := view
  unfold errorObservation
  dsimp only
  rw [pc, sp, tp, nil, tab, code, ptr, len, obj]
  exact congrArg (ErrorObservation.mk _ _ _ _ _ _ _ _ _) bytes

/-- Two callers with the same checked error view agree on every
public field even if their other memory contents differ. -/
theorem ErrorView.agree (left : ErrorView s verdict) (right : ErrorView t verdict) :
    errorObservation s = errorObservation t :=
  left.reads.trans right.reads.symm

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ErrorView.reads
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ErrorView.agree

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
