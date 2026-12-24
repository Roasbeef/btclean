import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputReach
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPosition

/-!
  # The first effective RV64 output position

  The zero-output comparison precedes any row load. The separate
  NONE continuation already points at the lock-time writer.

  Checked claims:
  * The output test carries the pointer and constants for a blank row.
  * Zero-count paths do not require an output read.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : script.length ≤ 10000}

/-- A reachable output position carries both strides and the
three registers used to construct and check blank outputs. -/
def OutputRegisters (j : Nat) (r : Nat → Word) : Prop :=
  OutputRegs j r ∧ r 22 = hashFrame + 512 ∧ r 23 = 28 ∧ r 24 = -1

/-- An effective position is a row decision or the exact exit
after the last effective output. -/
def OutputAt (body : TxBody) (i j : Nat) (method : UInt8) (s : State) : Prop :=
  let n := outputCount body i method.toUInt32
  s.pc = (if j < n then coreRV64SignatureHashBase + 1172 else coreRV64SignatureHashBase + 710) ∧
    (j < n → OutputRegisters j s.regs)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked zero test and register setup establish the first
effective position. NONE already reached its exit through its own link. -/
theorem Sending.first (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (pc : s.pc = outputLink method) :
    CheckedArrives permissions s fun t =>
      OutputAt body i 0 method t ∧ Sending entry body i method bytes t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  unfold outputLink at pc
  by_cases empty : isNone method.toUInt32
  · rw [ite_eq_left empty] at pc
    exact ⟨s, .refl, by simpa [OutputAt, outputCount, empty] using pc, h⟩
  rw [ite_eq_right empty] at pc
  let n := outputCount body i method.toUInt32
  have bound : n ≤ 2 ^ 17 := (Core.Legacy.outputCount_valid regular).trans limits.outputs
  have count : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  obtain ⟨top, gp, tp⟩ := h.base
  have number : s.regs 18 = word n := h.count empty
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 1126, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [number]
  by_cases active : 0 < n
  · have nz : word n ≠ 0 := by
      intro zero
      rw [zero] at count
      change 0 = _ at count
      omega
    rw [ite_eq_right (by simpa using nz)]
    rv_window mapped ex
    rw [top]
    refine ⟨_, .refl, ⟨?_, fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩,
      ⟨top, gp, tp⟩, h.count, h.args, h.mode, h.saved, h.writes, h.stream⟩
    rw [ite_eq_left active]
    rfl
  have zero : n = 0 := by omega
  rw [ite_eq_left (by rw [zero]; decide)]
  refine ⟨_, .refl, ⟨?_, fun a => False.elim (active a)⟩, ⟨top, gp, tp⟩,
    h.count, h.args, h.mode, h.saved, h.writes, h.stream⟩
  rw [ite_eq_right active]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
