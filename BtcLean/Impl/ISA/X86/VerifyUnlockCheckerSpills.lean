import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEntry
import BtcLean.Impl.ISA.X86.EvalCheckerShape
import BtcLean.Impl.ISA.X86.EvalCheckerReturn

/-!
  # The transaction checker frame inside EvalChecksig

  The 216-byte checker frame fits below the link from EvalChecksig
  and inside the earlier scan interval. The new stores leave both
  the original input data and the success byte above the link intact.

  Checked claims:
  * The six pushes and the local guard preserve all non-frame reads.
  * The saved values, canary, success byte and +716 link are readable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The local frame begins 224 bytes below the EvalChecksig stack pointer. -/
def checkerSP : Word := helperSP - 224

/-- The checker saves a guard below the six registers. -/
def checkerSaves (entry : State) : Memory :=
  storeLE 8 (spills entry.mem checkerSP entry.regs) (checkerSP + 152)
    (readLE entry.mem (0x6000 + 40) 8)

/-- The six pushes change no reads outside the checker frame. -/
theorem checkerFrame (entry : State) :
    Scan.Framed entry.mem (spills entry.mem checkerSP entry.regs) checkerSP 216 := by
  unfold spills
  iterate 6 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The seventh store also stays below the link. -/
theorem checkerGuardFrame (entry : State) :
    Scan.Framed entry.mem (checkerSaves entry) checkerSP 216 :=
  Scan.Framed.write (by decide) (checkerFrame entry)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All original caller data remain readable across a checker-local update. -/
theorem CheckerData.retain (h : CheckerData hash signature key array ptr address m)
    (frame : Scan.Framed m heap checkerSP 216) (size : hash.length = 20)
    (limit : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address heap :=
  h.after (fun a n low _ => frame a n (low.storeField 64 216 (by decide))) size limit

omit supplied in
/-- Both caller words above the six spills survive, and the guard
at +152 agrees with the actual TLS word. -/
theorem CheckerCall.savedWords (h : CheckerCall array result entry) :
    let m := checkerSaves entry
    readLE m (checkerSP + 216) 8 = coreAMD64EvalCheckSigBase + 716 ∧
    readLE m (helperSP + 8) 1 = 1 ∧
    readLE m (checkerSP + 152#64) 8 = readLE m (0x6000 + 40) 8 := by
  have keep := checkerGuardFrame entry
  dsimp only
  rw [keep _ _ (separate (by decide) (by decide) (by decide)),
    keep (helperSP + 8) 1 (separate (by decide) (by decide) (by decide)),
    keep (0x6000 + 40) 8 (separate (by decide) (by decide) (by decide))]
  exact ⟨h.words.1, h.words.2, Scan.read_eight ..⟩

omit supplied in
/-- The six saved words retain the incoming caller registers. -/
theorem checkerSaved (entry : State) :
    let m := checkerSaves entry
    readLE m (checkerSP + 168) 8 = entry.regs 3 ∧
    readLE m (checkerSP + 176) 8 = entry.regs 12 ∧
    readLE m (checkerSP + 184) 8 = entry.regs 13 ∧
    readLE m (checkerSP + 192) 8 = entry.regs 14 ∧
    readLE m (checkerSP + 200) 8 = entry.regs 15 ∧
    readLE m (checkerSP + 208) 8 = entry.regs 5 := by
  simp (disch := first | apply separate <;> decide | fail) only
    [checkerSaves, spills, DisjointRead.read_store, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
