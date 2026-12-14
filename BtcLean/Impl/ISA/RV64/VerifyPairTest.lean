import BtcLean.Impl.ISA.RV64.VerifyPairPushed

/-!
  # The RV64 truth test on a two-item stack

  The verifier subtracts one header from the actual stack end.
  At depth two this selects the second header at offset 24.
  The scan reads that payload, even when the first is longer.

  Checked claims:
  * The linked verifier chooses the branch given by castToBool
    of the second payload, including the negative-zero case.
  * Both headers and both payloads remain unchanged at either branch.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer)

set_option maxRecDepth 65536

variable {p : Permissions} {live remaining : Word → Prop} {response : State → Option State}
  {base eval bias fn move sp low guard canary data stop ptr dest array addr a : Word}
  {m : Memory} {r regs : Nat → Word} {s t u : State} {n k : Nat}
  {op next : UInt8} {token item : Script.Token} {tail rest bytes payload : List UInt8}

/-- On a full two-item stack the two pointer loads use offsets 24
and 32. The checked truth scan therefore examines the second payload. -/
theorem secondItem (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (ok : regs 10 = 1)
    (stack : Output.Header m (sp + 56) array (array + 48) (array + 48))
    (elements : Span p.readable array 48) (words : array.toNat % 8 = 0)
    (start : readLE m (array + 24) 8 = data) (finish : readLE m (array + 24 + 8) 8 = stop)
    (view : ScriptRange m data stop bytes) (read : Span p.readable data bytes.length)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩
      (TopChoice base sp guard r regs m (Script.castToBool bytes)) := by
  have last : readLE m (sp + 64) 8 = array + 48 := by
    have h := stack.2.1
    rw [BitVec.add_assoc] at h
    exact h
  have pos : array + 48 + -24 = array + 24 := by rw [BitVec.add_assoc]; rfl
  have next : array + 48 + -16 = array + 32 := by rw [BitVec.add_assoc]; rfl
  rw [BitVec.add_assoc] at finish
  refine topItem mapped access aligned live ok stack.1 last ?_ ?_ ?_
    (by rw [pos]; exact start) (by rw [next]; exact finish) view read ex
  · intro equal
    have h := congrArg (· - array) equal
    rw [BitVec.sub_self, BitVec.add_comm array, BitVec.add_sub_cancel] at h
    exact absurd h (by decide)
  · rw [pos]
    exact Spend.rvSlot elements words (by decide) (by decide) (by decide)
  · rw [next]
    exact Spend.rvSlot elements words (by decide) (by decide) (by decide)

/-- The locking interpreter's actual return leads to the truth
branch for precisely the second payload. The witness and stack
registers are the original verifier values. -/
theorem PairPushed.test
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (bound : payload.length ≤ 520)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (mapped : Text.Mapped base truthCode t.mem) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p t (TopChoice base sp guard r s.regs t.mem (Script.castToBool payload)) := by
  obtain ⟨_, arrayBlock, data⟩ := run.allocations
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨_, link, dst, _, _, _, _, _, _, _, args⟩ := call
  obtain ⟨_, ret, restored, ok, header, _, holds, _⟩ := run
  dsimp only at ret restored ok header holds
  rw [link] at ret
  subst pc
  rw [dst] at header
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  have kept : Live r sp guard regs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  have input : ScriptRange heap addr (addr + word payload.length) payload := by
    refine ⟨?_, by omega, holds.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show payload.length < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt data.2.2.2.1
  have words := arrayBlock.2.2.1
  obtain ⟨u, path, site, same, intact, yes, witness, stack⟩ :=
    secondItem mapped access aligned kept ok header arrayBlock.1.2.1 (by omega)
      holds.1.1 holds.1.2.1 input data.1.2.1 ex
  exact ⟨u, path, site, same, intact, yes, witness.trans s2, stack.trans s10⟩

/-- Both payloads still have their exact addresses and capacities
in the two slots when the verifier takes either truth branch. -/
theorem PairPushed.items
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (choice : TopChoice base sp guard r s.regs t.mem (Script.castToBool payload) u) :
    Output.Header u.mem (sp + 56) array (array + 48) (array + 48) ∧
    Output.Holds u.mem array ptr (ptr + word bytes.length) bytes ∧
    Output.Holds u.mem (array + 24) addr (addr + word payload.length) payload := by
  obtain ⟨_, _, dst, _⟩ := call
  obtain ⟨_, _, _, _, header, first, second, _⟩ := run
  rw [choice.2.1, ← dst]
  exact ⟨header, first, second⟩

end BtcLean.Impl.ISA.RV64.Verify
