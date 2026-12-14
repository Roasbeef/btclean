import BtcLean.Impl.ISA.RV64.EvalNopHandler
import BtcLean.Impl.ISA.RV64.EvalStackError
import BtcLean.Impl.ISA.RV64.EvalDirect
import BtcLean.Impl.ISA.RV64.EvalInvalid
import BtcLean.Impl.ISA.RV64.EvalDisabledError
import BtcLean.Impl.ISA.Spend.OpcodeFailure

/-!
  # Failing RV64 opcodes after an active prefix

  Checked claims:
  * The count limit takes priority for a counted operation at 201.
    OP_RESERVED remains uncounted and takes the invalid branch.
  * Otherwise the selected handlers report the status associated
    with the disabled, invalid, stack or direct failure.
  * After any legal OP_NOP prefix from entry with an empty stack,
    these paths restore the caller and return false.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {count code : Nat} {op : UInt8}
  {t : State} {bytes tail : List UInt8}

/-- A counted opcode at 201 takes the count error. Every other
listed failure runs its own handler with the empty main stack. -/
theorem AtHandler.returns_failure {pos : Nat}
    (h : AtHandler p m r base sp guard canary stop pos count op t)
    (env : NopInputs p m r base sp)
    (empty : readLE m (r 10 + 8) 8 = readLE m (r 10) 8)
    (limit : count ≤ 201) (bad : Spend.OpcodeFailure op code) :
    Returns p t (Failed (word (Spend.failureStatus count op code)) r m sp) := by
  unfold Spend.failureStatus
  split
  · next full =>
      obtain ⟨rfl, high⟩ := full
      obtain ⟨pc, regs, heap⟩ := t
      obtain ⟨target, ⟨top, gp, tp, _, _, err⟩, _, _, _, _, _, _, frame, saved, exit⟩ := h
      dsimp only at target top gp tp err frame exit
      have atLimit : opcodeOffset op 201 = 742 := by
        simp [opcodeOffset, show ¬op.toNat ≤ 78 by omega, Nat.not_le_of_lt high]
      rw [atLimit] at target
      subst pc
      obtain ⟨before, after, run, ret, step, addr, restored, failed, status⟩ :=
        returns_countError exit top gp tp err
      exact ⟨before, after, run, ret, step, addr, restored, failed, _, frame, status⟩
  next room =>
    have selected := h.withRoom (by omega)
    rcases bad with ⟨disabled, rfl⟩ | ⟨invalid, rfl⟩ | ⟨required, rfl⟩ | direct
    · have high := Spend.disabled_counted disabled
      have branch : opcodeOffset op 0 = 858 := by
        simp [opcodeOffset, show ¬op.toNat ≤ 78 by omega, Nat.not_le_of_lt high,
          chargedOffset, disabled]
      obtain ⟨pc, regs, heap⟩ := t
      obtain ⟨target, ⟨top, gp, tp, _, _, err⟩, _, _, _, _, _, _, frame, saved, exit⟩ := selected
      dsimp only at target top gp tp err frame exit
      rw [branch] at target
      subst pc
      obtain ⟨before, after, run, ret, step, addr, restored, failed, status⟩ :=
        returns_disabledError exit top gp tp err
      exact ⟨before, after, run, ret, step, addr, restored, failed, _, frame, status⟩
    · exact selected.returns_invalid invalid
    · exact selected.returns_underflow required env.stack env.aligned env.stackSafe.1
        env.stackSafe.2 empty (by
          have read := env.invRead
          rw [BitVec.add_assoc] at read
          exact read)
    · exact selected.returns_direct direct

/-- From linked interpreter entry, the failing opcode after up to
201 OP_NOPs returns false with the first applicable status code. -/
theorem returns_opcodeFailure (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (empty : readLE m (r 10 + 8) 8 = readLE m (r 10) 8)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (small : bytes.length ≤ 10000)
    (shape : bytes = List.replicate count 97 ++ op :: tail)
    (limit : count ≤ 201) (bad : Spend.OpcodeFailure op code)
    (read : CopiesOpcode op count → op.toNat - 79 ≤ 107 →
      DataAccess p.readable (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    Returns p ⟨base, r, m⟩ (Failed (word (Spend.failureStatus count op code)) r m sp) := by
  obtain ⟨t, path, selected⟩ :=
    handlerAfterNops prog env apart readable small shape limit (.inr bad.bounds.1)
      bad.bounds.2 (fun _ => read)
  exact Returns.prepend path (selected.returns_failure env empty limit bad)

end BtcLean.Impl.ISA.RV64.Eval
