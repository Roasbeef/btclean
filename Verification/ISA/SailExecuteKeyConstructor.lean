import SailExecuteKeyRAM

/-!
  # Pairing the actual P2PKH constructor under ordinary RAM

  The engine uses the selected scriptSig slot and the 25-byte
  locking script. The four service responses, their allocation
  addresses and the resulting state are the same as for NewEngine.

  Checked claims:
  * The installed caller yields one checked constructor return with
    a Sail step for each client instruction.
  * The returned memory contains the certified DropN and DupN text.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live respond prior returnedPtrs)
open EngineWitness.Split (regs)
open PushFixture (ram ordinary)
open Spend (PushSequence keyHashLength)
open EngineWitness (Segment)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The checked and Sail constructor runs share a single start,
four allocation sites and the same reached engine state. -/
def Constructed (m : Memory) (i : Nat) (sig pk : List UInt8) (s : State) : Prop :=
  NewEngine.Returned (executeOnly ram) live respond old (EngineWitness.window 0)
      (EngineWitness.window 1) (EngineWitness.window 2) (EngineWitness.window 3) (regs i pk) m
      0xc000 (word sig.length) (word sig.length) s ∧
    PairedConstructor ram live respond old (EngineWitness.window 0) (EngineWitness.window 1)
      (EngineWitness.window 2) (EngineWitness.window 3) m (regs i pk) s

/-- A selected P2PKH input with two positive pushes constructs the
engine in the supplied memory and pairs the whole client with Sail. -/
theorem construct (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ s, Constructed m i sig (Script.payToPubKeyHashScript h) s := by
  let pk := Script.payToPubKeyHashScript h
  let e := entry valid fit ok
  obtain ⟨_, env, zero, stack, runtime, apart, free, parser, src, ctx, length, support,
    allocations, tx, even, images, code, dispatch, _⟩ := machine valid fit unlock size ok
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have nz : word sig.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    have pos := List.length_pos_of_ne_nil (unlock.nil_iff.not.mpr (by simp))
    simp [word] at len
    omega
  have off (mask : Word) : ((regs i pk 15).truncate 32).zeroExtend 64 &&& mask = 0 := by
    rw [zero]
    simp
  have room : (readLE m (regs i pk 27 + 16) 8).toNat < (old + 128).toNat := by
    rw [EngineWitness.DigestLayout.guardIn ok]
    decide
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    NewEngine.returns_unlessHash (sig := sig) (execute_setup env) e (.inl nz)
      (off 32) (off 1024) (.inl (off 1)) stack src.access.guard room
      (execute_objects runtime) (fun _ _ _ via => apart _ _ _ (execute_pair via)) free
      (execute_parser parser) (execute_input src) (execute_input ctx) length small bound
      (execute_stacks support) (execute_allocations allocations) (off 256) (off 4096) tx even
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨s, ret, paired_newEngine ret ordinary
    (execute_safe env support parser images code dispatch (fun _ _ keep _ => keep))
    (execute_loaded env support parser images code dispatch (fun _ _ _ _ => rfl))⟩

/-- The actual constructor state retains the certified executable
family, including the joined DropN and DupN helpers. -/
theorem Constructed.loaded
    (built : Constructed m i sig (Script.payToPubKeyHashScript h) s)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    Loaded ram DupImages s.mem ∧ ∀ a code, DupImages a code → Span (prior 5) a code.size := by
  obtain ⟨_, env, _, _, _, _, _, parser, _, _, _, support, _, _, _,
    images, code, dispatch, _, drop, checks, _⟩ := machine valid fit unlock size ok
  obtain ⟨_, _, _, _, success⟩ := execute_returned built.1
  have kept := (Execute.returnedFrame success).kept
  have text := return_text env support parser images code dispatch drop checks kept
  exact dup_loaded text (helper ok) kept

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.construct
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Constructed.loaded

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
