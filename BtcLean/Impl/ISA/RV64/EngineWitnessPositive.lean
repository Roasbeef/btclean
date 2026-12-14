import BtcLean.Impl.ISA.RV64.EngineWitnessSetup
import BtcLean.Impl.ISA.Spend.PositiveAgreement

/-!
  # A reachable RV64 btcd OP_1 entry

  This witness selects input zero of three, with a nil scriptSig,
  one OP_1 locking byte and zero machine flags. The constructor and
  Execute use the same permissions, responder and linked memory.
  The construction needs no trace or received verdict.

  Checked claims:
  * The fixture satisfies Execute.PositiveEntry without hypotheses.
  * The linked constructor and Execute have a checked accepting run.
  * The reached conversion sees the size and message in the fixture.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

/-- There is a closed entry instance for OP_1 on the first of three
inputs, with an empty unlocking script and all machine flags clear. -/
theorem positiveEntry :
    PositiveEntry permissions live respond memory regs old 0x5000 entry 81 1 := by
  refine ⟨setup, by decide, by decide, by decide, by decide, by decide,
    by rw [guard]; decide, objects, apart, stackClear, unlocking, locking, rfl,
    stackSetup, stackAllocations, transaction, by decide, ?_,
    text 24 rfl (by decide +kernel), text 30 rfl (by decide +kernel),
    text 32 rfl (by decide +kernel), descriptor 38 rfl (by decide +kernel),
    by rw [guard]; decide, readable (by decide), ?_, ?_, by decide, positiveCalls⟩
  · exact ⟨text 27 rfl (by decide +kernel), text 28 rfl (by decide +kernel),
      text 26 rfl (by decide +kernel)⟩
  · exact ⟨text 35 rfl (by decide +kernel), text 22 rfl (by decide +kernel),
      text 18 rfl (by decide +kernel), descriptor 43 rfl (by decide +kernel)⟩
  · exact ⟨text 25 rfl (by decide +kernel), text 33 rfl (by decide +kernel),
      text 34 rfl (by decide +kernel)⟩

/-- The linked constructor and Execute accept the concrete fixture
after the four constructor requests, the number allocation and the
ignored alternate-stack conversion. -/
theorem positiveRun :
    PositiveRun permissions live respond memory regs old entry.script entry.cap 0x5000 true := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, room, runtime, away, free,
    first, second, size, support, alloc, src, even, images, code, dispatch, push, elem,
    deeper, table, drop, checks, link, calls⟩ := positiveEntry
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOne (sig := []) (pk := [81]) env entry (.inr (by decide))
      clean pushOnly (by decide) stack second.access.guard room runtime away free
      first second size (by decide) (by decide) support alloc minimal witness src even
  obtain ⟨buf, before, t, path, decoded, step, ok⟩ :=
    executePositive (n := 1) constructed env images second code dispatch push support elem
      table stack free away drop checks deeper size (by decide) (by decide) (by decide)
      0x5000 link (calls vm pair main alt s constructed)
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, step, ok⟩

private theorem fixed {a b : State} (path : CheckedTrace permissions a b) :
    Tokenizer.Keeps (fun x => 0x400000 ≤ x.toNat ∧ x.toNat < 0x1000000) a.mem b.mem := by
  intro x hx
  apply path.frame
  unfold permissions
  dsimp only
  omega

/-- The actual conversion on the accepting execution sees a 24-byte
error type and the entire 46-byte fixture message. Its response copies
code 28 and the two words of that message header. -/
theorem dropReadbacks :
    ∃ vm pair main alt s protect buf mid call back last t,
      Returned permissions live respond old vm pair main alt regs memory
        entry.script 0 entry.cap s ∧
      ViaNumber permissions protect respond (numberBase old) (regs 27) buf (invoke s 0x5000) mid ∧
      CheckedTrace permissions mid call ∧ call.pc = btcdRV64ConvTBase ∧
      call.regs 10 = readLE call.mem (btcdRV64ErrorITabBase + 8) 8 ∧
      readLE call.mem (call.regs 10) 8 = 24 ∧
      Text.Mapped 0x5b0457 dropText call.mem ∧ respond call = some back ∧
      Spend.ErrorAt back.mem (back.regs 10) 28 0x5b0457 46 ∧
      CheckedTrace permissions back last ∧ (∃ k, fetch last = some (.jalr 0 1 0, k)) ∧
      CheckedStep permissions last t ∧ Accepted live memory old vm 0x5000 (regs 27) true t := by
  obtain ⟨vm, pair, main, alt, s, buf, last, t, ret, path, finish⟩ := positiveRun
  obtain ⟨protect, _, mid, via, call, back, trace, pc, _, _, _, typ, _, value,
    reply, _, copy, tail⟩ := path
  refine ⟨vm, pair, main, alt, s, protect, buf, mid, call, back, last, t, ret, via,
    trace, pc, ?_, ?_, ?_, reply, copy.fields value, tail, finish⟩
  all_goals
    obtain ⟨_, _, _, _, success⟩ := ret
    have kept := (returnedFrame success).kept
    obtain ⟨a, b, before, req, result, _, _, _, after⟩ := via
    rw [numberReply req] at result
    cases result
    have same : Tokenizer.Keeps (fun x => 0x400000 ≤ x.toNat ∧ x.toNat < 0x1000000)
        s.mem call.mem :=
      fun x hx => ((fixed (after.trans trace)) x hx).trans ((fixed before) x hx)
  · exact typ.trans ((same.read (interval (by decide) (fun _ lo hi =>
      ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩))).trans
        ((kept _ _ (high (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))).trans errorSize.1)).symm
  · rw [typ]
    exact (same.read (interval (by decide) (fun _ lo hi =>
      ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩))).trans
        ((kept _ _ (high (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))).trans errorSize.2.2)
  · apply same.mapped
    · exact interval (by decide +kernel) (fun _ lo hi =>
        ⟨le_trans (by decide) lo, hi.trans_le (by decide +kernel)⟩)
    · exact kept.mapped (high (by decide) (by decide +kernel))
        (separate (by decide) (by decide +kernel) (by decide +kernel)) dropMessage.2

end BtcLean.Impl.ISA.RV64.EngineWitness
