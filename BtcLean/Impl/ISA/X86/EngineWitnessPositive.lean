import BtcLean.Impl.ISA.X86.EngineWitnessSetup
import BtcLean.Impl.ISA.Spend.PositiveAgreement
import BtcLean.Impl.ISA.Spend.PositiveExample

/-!
  # A reachable AMD64 btcd OP_1 entry

  This fixture selects the first of three inputs. Its scriptSig
  is empty and its spent coin has a single OP_1 locking byte. The
  machine flags are clear. The constructor and Execute use the same
  permissions, linked memory and pure runtime responder.

  Checked claims:
  * The entry satisfies the existing Execute.PositiveEntry predicate.
  * The checked machine return agrees with scriptCheck at the selected
    transaction index of the shared example.
  * Both return true. The actual conversion sees the fixture type size
    and message before copying the three error words.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old live Segment high separate interval dropText)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The AMD64 entry checks all image, stack, callee and runtime
requirements for the empty scriptSig and single OP_1. -/
theorem positiveEntry :
    PositiveEntry permissions live respond memory regs .unknown old 0 0x5000 entry 81 1 := by
  have link : readLE memory (regs 4) 8 = 0x5000 := Segment.readField (i := 17) ordered rfl
  refine ⟨setup, by decide, by decide, by decide, by decide, by decide, rfl, rfl,
    by rw [guard]; decide, objects, apart, stackClear, unlocking, locking, rfl,
    stackSetup, stackAllocations, transaction, by rw [link]; decide, ?_, ?_,
    text 29 rfl (by decide +kernel), descriptor 35 rfl (by decide +kernel),
    by rw [guard]; decide, ?_, ?_, by decide, positiveCalls⟩
  · exact ⟨text 24 rfl (by decide +kernel), text 25 rfl (by decide +kernel),
      text 23 rfl (by decide +kernel)⟩
  · exact ⟨text 21 rfl (by decide +kernel), text 27 rfl (by decide +kernel),
      descriptor 41 rfl (by decide +kernel), readable (by decide)⟩
  · exact ⟨text 32 rfl (by decide +kernel), text 18 rfl (by decide +kernel),
      descriptor 40 rfl (by decide +kernel)⟩
  · exact ⟨text 22 rfl (by decide +kernel), text 30 rfl (by decide +kernel),
      text 31 rfl (by decide +kernel)⟩

/-- The checked AMD64 run agrees with scriptCheck for the selected
input and spent coin of the concrete three-input transaction. -/
theorem agrees :
    PositiveRun permissions live respond memory regs .unknown old 0 entry.script entry.cap 0x5000
      (Script.scriptCheck PositiveExample.flags PositiveExample.coins PositiveExample.index
        PositiveExample.tx) := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, lo, hi, room, runtime, away, free,
    first, second, size, support, alloc, src, canonical, images, code, push, elem, deeper,
    drop, checks, link, calls⟩ := positiveEntry
  exact Execute.returns_positive (n := 1) PositiveExample.flags PositiveExample.ordered
    PositiveExample.selected PositiveExample.spent PositiveExample.sig PositiveExample.pk
    (by decide) (by decide) (by decide) PositiveExample.allowed env entry clean pushOnly
    minimal witness stack lo hi room runtime away free first second size support alloc
    src canonical images code push elem deeper drop checks 0x5000 link calls

/-- The AMD64 constructor and Execute return acceptance on this fixture. -/
theorem positiveRun :
    PositiveRun permissions live respond memory regs .unknown old 0 entry.script entry.cap
      0x5000 true := by
  rw [← PositiveExample.accepted]
  exact agrees

private theorem fixed {a b : State} (path : CheckedTrace permissions a b) :
    Tokenizer.Keeps (fun x => 0x800000 ≤ x.toNat ∧ x.toNat < 0x1000000) a.mem b.mem := by
  intro x hx
  apply path.frame
  simp only [permissions, RV64.EngineWitness.permissions]
  omega

/-- The actual conversion on the accepting execution sees a 24-byte
error type and the entire 46-byte fixture message. Its response copies
code 28 and the two words of that message header. -/
theorem dropReadbacks :
    ∃ vm pair main alt s protect buf mid call back last t,
      Returned permissions live respond old 0 vm pair main alt regs .unknown memory
        entry.script 0 entry.cap s ∧
      ViaNumber permissions protect respond (numberBase old) 0 (regs 14) buf
        (invoke s 0x5000) mid ∧
      CheckedTrace permissions mid call ∧ call.pc = btcdAMD64ConvTBase ∧
      call.regs 0 = readLE call.mem (btcdAMD64ErrorITabBase + 8) 8 ∧
      readLE call.mem (call.regs 0) 8 = 24 ∧
      Mapped 0xad7d6f dropText call.mem ∧ respond call = some back ∧
      Spend.ErrorAt back.mem (back.regs 0) 28 0xad7d6f 46 ∧
      CheckedTrace permissions back last ∧
      firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
      CheckedStep permissions last t ∧
      Accepted live memory old 0 vm (regs 5) 0x5000 (regs 14) true t := by
  obtain ⟨vm, pair, main, alt, s, buf, last, t, ret, path, finish⟩ := positiveRun
  obtain ⟨protect, _, mid, via, call, back, trace, pc, _, _, _, _, typ, _, value,
    reply, _, copy, tail⟩ := path
  obtain ⟨_, _, _, _, success⟩ := id ret
  have kept := (returnedFrame success).kept
  have pushed : Tokenizer.Keeps (fun x => 0x800000 ≤ x.toNat ∧ x.toNat < 0x1000000)
      s.mem (invoke s 0x5000).mem := by
    intro x hx
    change storeLE 8 s.mem (s.regs 4 - 8) 0x5000 x = s.mem x
    rw [success.2.1, BitVec.add_sub_cancel]
    apply UserSpan.store (writable (by decide : 0x7000 ≤ (regs 4).toNat)
      (by decide : (regs 4).toNat + 8 ≤ 0x9000))
    simp only [permissions, RV64.EngineWitness.permissions]
    omega
  have same : Tokenizer.Keeps (fun x => 0x800000 ≤ x.toNat ∧ x.toNat < 0x1000000)
      s.mem call.mem := by
    obtain ⟨a, b, before, req, result, _, _, _, after⟩ := via
    rw [numberReply req] at result
    cases result
    exact fun x hx => ((fixed (after.trans trace)) x hx).trans
      (((fixed before) x hx).trans (pushed x hx))
  refine ⟨vm, pair, main, alt, s, protect, buf, mid, call, back, last, t, ret, via,
    trace, pc, ?_, ?_, ?_, reply, copy.fields value, tail, finish⟩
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

end BtcLean.Impl.ISA.X86.EngineWitness
