import BtcLean.Impl.ISA.X86.VerifyPairExampleEntry
import BtcLean.Impl.ISA.X86.EvalPayloadSequencePath

/-!
  # Classifying reached calls in the x86-64 two-push example

  The five-byte program starts with a direct push of zero. The
  second token is PUSHDATA1 of one. Both reader calls use one
  byte. The second insertion replaces the full one-slot array.

  Checked claims:
  * Every checked history ends at one of two concrete positions.
  * Only the second position has exhausted the script.
-/

namespace BtcLean.Impl.ISA.X86.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.StackItems (Items withItems)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend
open VerifyWitness (sp low regs)
open VerifyPairExample
open Eval.Payload.Sequence
open Tokenizer (word)

set_option maxRecDepth 65536

variable {h next : Mark} {s t : State} {buf stack array ptr : Word}

/-- The two payloads are stored in chronological order. -/
def values : Items := [(0x5800, [0]), (0x29600, [1])]

/-- The direct push has filled the first slot and consumed two bytes. -/
def direct (s : State) : Mark :=
  ⟨s, 0x5600, 1, [(0x5800, [0])], 0x4900, 1, [0], regs 6 + 2, [76, 1, 1]⟩

/-- The second push has doubled capacity and consumed all five bytes. -/
def prefixed (s : State) : Mark :=
  ⟨s, 0x29400, 2, values, 0x4900, 1, [1], regs 6 + 5, []⟩

private theorem initial (path : Initial permissions live respond
    (0 + coreAMD64EvalScriptBase) 0x5300 sp low (regs 6) PushExample.bytes s h) :
    h = direct h.state := by
  obtain ⟨op, tail, token, rest, dest, array, ptr, entry, copied, state,
    bytes, parse, read, insert, _, _, rfl⟩ := path
  change (1 : UInt8) :: [0, 76, 1, 1] = op :: tail at bytes
  obtain ⟨rfl, rfl⟩ := List.cons.inj bytes
  rw [decoded.1, Option.some.injEq, Prod.mk.injEq] at parse
  obtain ⟨rfl, rfl⟩ := parse
  obtain rfl := readerAddress read
  obtain ⟨_, _, ⟨_, ⟨_, one, two⟩, _⟩, _⟩ := insert
  obtain ⟨rfl, rfl⟩ := addresses small one two
  rfl

/-- The second token's one-byte read takes the reuse branch and
returns the exact original reader buffer. -/
theorem reused (path : Loaded permissions live respond (0 + coreAMD64EvalScriptBase)
    sp low 0x6000 (regs 6 + 5) (direct s) buf 1 t) : buf = 0x4900 := by
  obtain ⟨_, _, ⟨_, read, _⟩, _⟩ := path
  rw [ite_eq_left (show 1 ≤ (direct s).cap from le_rfl)] at read
  exact read.1

private theorem advance (path : Iteration permissions live respond 0 0x5300
    sp low 0x6000 stack (regs 6 + 5) (direct s) next) : next = prefixed next.state := by
  obtain ⟨op, tail, token, rest, buf, loaded, array, count, ptr, state,
    bytes, parse, read, added, rfl⟩ := path
  change (76 : UInt8) :: [1, 1] = op :: tail at bytes
  obtain ⟨rfl, rfl⟩ := List.cons.inj bytes
  rw [decoded.2, Option.some.injEq, Prod.mk.injEq] at parse
  obtain ⟨rfl, rfl⟩ := parse
  have addr := reused read
  subst buf
  obtain ⟨_, placed, _⟩ := added
  rw [Placed,
    ite_eq_left (show (direct s).items.length = (direct s).count from rfl)] at placed
  obtain ⟨rfl, _, _, _, _, ⟨_, _, _, ⟨_, _, ⟨_, one, two⟩, _⟩, _⟩, _⟩ := placed
  obtain ⟨rfl, rfl⟩ := addresses large one two
  rfl

/-- Any reached history has either consumed the direct push alone
or the full two-push program, with the corresponding concrete storage. -/
theorem history (path : History permissions live respond 0 0x5300 sp low 0x6000
    (regs 6) (regs 6 + 5) PushExample.bytes s h) :
    h = direct h.state ∨ h = prefixed h.state := by
  obtain ⟨start, first, steps⟩ := path
  induction steps with
  | refl => exact .inl (initial first)
  | tail _ step ih =>
    rcases ih with one | two
    · rw [one] at step
      exact .inr (advance step)
    rw [two] at step
    obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := step
    cases eq

/-- Exhaustion pins both copied addresses and the two-slot array. -/
theorem exhausted (path : History permissions live respond 0 0x5300 sp low 0x6000
    (regs 6) (regs 6 + 5) PushExample.bytes s h) (empty : h.rest = []) :
    h = prefixed h.state := by
  rcases history path with one | two
  · rw [one] at empty
    cases empty
  exact two

end BtcLean.Impl.ISA.X86.VerifySequenceExample
