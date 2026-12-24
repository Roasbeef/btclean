import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputLive

/-!
  # The RV64 signing output cursor

  Each nonempty step starts at the test for SINGLE. With method
  one this branch uses the original output. The zero-count exit
  skips setup and never requires the unused row registers.

  Checked claims:
  * Empty vectors advance directly to lock time.
  * A live cursor begins at the first original output.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}
variable [supplied : Core.CallerMemory (BitVec 64)]



/-- An active row carries both its index and its 40-byte stride.
The selector compares the saved mode with three. -/
def OutputRegs (j : Nat) (r : Nat → Word) : Prop :=
  r 8 = word j ∧ r 9 = word (40 * j) ∧ r 19 = 3

/-- The loop sits at the next row or at the lock-time write. -/
def OutputPosition (body : TxBody) (j : Nat) (s : State) : Prop :=
  s.pc = (if j < body.outputs.val.length then coreRV64SignatureHashBase + 1172
    else coreRV64SignatureHashBase + 710) ∧
    (j < body.outputs.val.length → OutputRegs j s.regs)

/-- The zero-output test skips both the first row and its setup.
Otherwise the first record has index and byte offset zero. -/
theorem OutputLive.first (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (pc : s.pc = coreRV64SignatureHashBase + 1126) :
    CheckedArrives permissions s fun t =>
      OutputPosition body 0 t ∧ OutputLive entry body bytes t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  have n := limits.outputs
  have count : (word body.outputs.val.length).toNat = body.outputs.val.length :=
    Nat.mod_eq_of_lt (by omega)
  have args := h.args
  obtain ⟨top, gp, tp⟩ := h.base
  have number := args.1
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 1126, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [number]
  by_cases active : 0 < body.outputs.val.length
  · have nz : word body.outputs.val.length ≠ 0 := by
      intro zero
      rw [zero] at count
      change 0 = _ at count
      omega
    rw [ite_eq_right (by simpa using nz)]
    rv_window mapped ex
    refine ⟨_, .refl, ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, ⟨top, gp, tp⟩, args, h.mode, h.saved,
      h.writes, h.stream⟩
    rw [ite_eq_left active]
    rfl
  have zero : body.outputs.val.length = 0 := by omega
  rw [ite_eq_left (by rw [zero]; decide)]
  refine ⟨_, .refl, ⟨?_, fun a => False.elim (active a)⟩, ⟨top, gp, tp⟩, args, h.mode,
    h.saved, h.writes, h.stream⟩
  rw [ite_eq_right active]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
