import BtcLean.Impl.ISA.RV64.VerifyZeroSpend
import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend
import BtcLean.Impl.ISA.RV64.EvalPayloadReturn

/-!
  # The RV64 verifier's stack test for a nonempty push

  The interpreter returned true. Its result includes a one-element
  vector in the verifier frame and the bytes copied from the reader.
  The verifier scans that allocation before reaching the template
  checks or the eval-false branch.

  Checked claims:
  * All mapped caller instructions survive the three allocations,
    the optional copy call and the reader release.
  * The actual last stack element selects exactly castToBool,
    including negative zero in the last byte.
  * Both allocations and the recorded capacity support cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {response : State → Option State} {s t : State}
  {base eval fn sp guard low fresh ptr buf a : Word} {bytes : List UInt8} {n : Nat}

/-- The linked interpreter calls, two retained allocations, final
return instruction, stack contents and caller-visible effects. -/
def Pushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (eval fn sp buf fresh ptr : Word) (bytes : List UInt8) (s t : State) : Prop :=
  (∃ back before, Eval.Payload.Calls p live response eval fn (child sp) buf fresh ptr
      bytes.length s back ∧ CheckedTrace p back before ∧
    (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before t) ∧
    StackMove.Allocation live p fresh ∧
    Heap.Fresh (StackCopy.withHeader live fresh) p.readable p.writable 0 0 ptr bytes.length ∧
    Eval.Payload.Success live s.regs (child sp) fresh ptr bytes s.mem t

/-- Live code lies outside the writable helper frame. The runtime can
reuse that frame without changing the verifier's instructions. -/
theorem Pushed.mapped {code : Array (BitVec 8)}
    (run : Pushed p live response eval fn sp buf fresh ptr bytes s t)
    (write : Span p.writable (child sp + -112) 112)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨back, before, ⟨entry, copied, first, insert, call, ask, _, abi⟩, path, _, step⟩ := run.1
  unfold Eval.Payload.Allocated at first
  have loaded := insert.mapped (first.mapped image ex span) ex span
  have protectedCode := Eval.Payload.retainPrior fresh ptr bytes.length span
    (Eval.writableApart write ex.2)
  exact CheckedTrace.mapped (path.tail step)
    (abi.2.2.mapped protectedCode (ask.1.mapped loaded ex.2)) ex.2

/-- The copy uses only the upper 112 bytes of the verifier's reserved
144-byte helper area, so it satisfies the common frame condition. -/
theorem Pushed.effects (run : Pushed p live response eval fn sp buf fresh ptr bytes s t)
    (stack : child sp = low + 144) :
    Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, effects⟩ := run
  intro x n span gap
  apply effects x n span
  rw [Eval.Numeric.readerBase stack]
  exact gap.storeField 32 112 (by decide)

/-- The interpreter leaves the original bytes at every protected
input range outside all frames and the optional status field. -/
theorem Pushed.read (run : Pushed p live response eval fn sp buf fresh ptr bytes s t)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (safe : Protected live sp low (r 15) a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inr data, status⟩
  apply Eq.trans _ (Eval.result_read _ (fields.outside safe.2.2))
  apply run.effects stack _ _ safe.1 safe.2.1 safe.2.2.2.1
  rw [dst]
  exact safe.2.2.1.storeField 56 24 (by decide)

/-- The stack destructor sees the exact owned payload address and capacity. -/
theorem Pushed.item (run : Pushed p live response eval fn sp buf fresh ptr bytes s t)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) :
    OneItem p t.mem sp fresh ptr (word bytes.length) := by
  obtain ⟨_, _, dst, _⟩ := call
  obtain ⟨_, alloc, _, _, _, _, header, ⟨⟨start, _, cap⟩, _⟩, _⟩ := run
  rw [dst] at header
  have aligned := alloc.2.2.1
  exact ⟨singleHeader header, alloc.1.1, alloc.1.2.1, by omega, start, cap⟩

/-- The linked stack test scans the returned payload and selects the
true branch exactly when the independent Script conversion does. -/
theorem Pushed.test (run : Pushed p live response eval fn sp buf fresh ptr bytes s t)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (bound : bytes.length ≤ 520)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (mapped : Text.Mapped base truthCode t.mem) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p t (TopChoice base sp guard r s.regs t.mem (Script.castToBool bytes)) := by
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨_, link, dst, _, _, _, _, _, _, _, args⟩ := call
  obtain ⟨_, element, data, ret, restored, ok, header, holds, _⟩ := run
  dsimp only at ret restored ok header holds
  rw [link] at ret
  subst pc
  rw [dst] at header
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  have kept : Live r sp guard regs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  have input : ScriptRange heap ptr (ptr + word bytes.length) bytes := by
    refine ⟨?_, by omega, holds.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bytes.length < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt data.2.2.2.1
  have words := element.2.2.1
  obtain ⟨u, path, site, same, intact, yes, witness, stack⟩ :=
    singleItem mapped access aligned kept ok header element.1.2.1 (by omega)
      holds.1.1 holds.1.2.1 input data.1.2.1 ex
  exact ⟨u, path, site, same, intact, yes, witness.trans s2, stack.trans s10⟩

end BtcLean.Impl.ISA.RV64.Verify
