import BtcLean.Impl.ISA.X86.EngineWitnessPush
import BtcLean.Impl.ISA.X86.EngineWitnessZeroReadback

/-!
  # The AMD64 two-push stack and conversion readbacks

  At the last dispatch both stack slots point into the original
  locking script. On the accepting path, DropN boxes an ignored
  error and PopBool reduces the main stack to one item.

  Checked claims:
  * The two complete slice headers and payloads occupy slots zero
    and one at the final Step depth check.
  * The only conversion sees the 24-byte type descriptor and the
    full 46-byte fixture message. The public return gives nil.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window Segment separate high interval dropText)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (Keeps)

set_option maxRecDepth 32768

/-- After the second dispatch, the one-byte zero and one occupy
successive slots. Both slices use the original backing array, with
capacity four at 0x1001 and capacity one at 0x1004. -/
theorem slots :
    ∃ s t, Returned permissions live respond old 0 (window 0) (window 1) (window 2)
      (window 3) regs .unknown memory entry.script 0 entry.cap s ∧
      CheckedTrace permissions (invoke s 0x5000) t ∧
      PushResult permissions live memory old 0 (window 0) (window 2) (regs 5) 0x5000
        (regs 14) (regs 0) 1 PushExample.bytes 5 PushExample.tokens t ∧
      SliceAt t.mem (window 2) 0x1001 1 4 ∧ t.mem 0x1001 = 0 ∧
      SliceAt t.mem (window 2 + 24) 0x1004 1 1 ∧ t.mem 0x1004 = 1 := by
  obtain ⟨vm, pair, main, alt, s, ret, _⟩ := accepted
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  obtain ⟨_, env, _, _, _, stack, _, _, _, _, _, _, image, _, ctx, length, _, _, _,
    images, code, _, _, _, sites⟩ := machine
  obtain ⟨outside, _⟩ := sites _ _ _ _ s ret
  obtain ⟨_, t, path, done⟩ :=
    executePushSequence ret env images image ctx code stack stackClear apart outside
      rfl length rfl (by decide) (by decide) PushExample.seq (by decide) 0x5000
  have first := done.items 0 (by decide)
  have second := done.items 1 (by decide)
  exact ⟨s, t, ret, path, done, first.header, first.contents 0 (by decide),
    second.header, second.contents 0 (by decide)⟩

private def immutable (x : Word) : Prop :=
  0x800000 ≤ x.toNat ∧ x.toNat < 0x1000000

private theorem unchanged : Keeps immutable EngineWitness.memory memory := by
  intro x hx
  have hi := hx.1
  change Segment.load (.image 0x1000 #[1, 0, 76, 1, 1] :: EngineWitness.parts.tail) x =
    Segment.load (.image 0x1000 #[81] :: EngineWitness.parts.tail) x
  simp only [Segment.load]
  rw [ite_eq_right, ite_eq_right]
  · change ¬x.toNat < 0x1000 + 1
    omega
  · change ¬x.toNat < 0x1000 + 5
    omega

/-- The sole conversion on the accepting path uses the fixture
descriptor and copies error 28. The public RET leaves depth one. -/
theorem dropReadbacks :
    ∃ s last t,
      Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
        regs .unknown memory entry.script 0 entry.cap s ∧
      ZeroNop.Conversion (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 dropText (invoke s 0x5000) last ∧
      firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep permissions last t ∧
      AcceptedAt live memory old 0 (window 0) (regs 5) 0x5000 (regs 14) true 1 t := by
  obtain ⟨vm, pair, main, alt, s, ret, _, last, t, decoded, step, path⟩ := accepted
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  rw [ite_eq_left rfl] at path
  obtain ⟨⟨call, back, trace, pc, _, _, caller, _, typ, _, value, reply, _, copy, tail⟩,
    result⟩ := path
  obtain ⟨_, _, _, _, success⟩ := id ret
  have kept := (returnedFrame success).kept
  have same : Keeps immutable s.mem call.mem := by
    intro x hx
    have fixed : ¬permissions.writable x := by
      unfold immutable at hx
      simp only [permissions, RV64.EngineWitness.permissions]
      omega
    rw [trace.frame fixed]
    change storeLE 8 s.mem (s.regs 4 - 8) 0x5000 x = s.mem x
    rw [success.2.1, BitVec.add_sub_cancel]
    exact UserSpan.store (writable (by decide : 0x7000 ≤ (regs 4).toNat)
      (by decide : (regs 4).toNat + 8 ≤ 0x9000)) fixed _ _
  refine ⟨s, last, t, ret, ⟨call, back, trace, pc, caller, ?_, ?_, value, dropMessage.1,
    ?_, reply, copy.fields value, tail⟩, decoded, step, result⟩
  · have span : RV64.Span immutable (btcdAMD64ErrorITabBase + 8) 8 :=
      interval (by decide) (fun _ lo hi => ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩)
    exact typ.trans ((same.read span).trans
      ((kept _ _ (high (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))).trans
        ((unchanged.read span).trans errorSize.1))).symm
  · rw [typ]
    have span : RV64.Span immutable (Tokenizer.errorType btcdAMD64ErrorITab) 8 :=
      interval (by decide) (fun _ lo hi => ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩)
    exact (same.read span).trans
      ((kept _ _ (high (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))).trans
        ((unchanged.read span).trans errorSize.2.2))
  · have span : RV64.Span immutable 0xad7d6f dropText.size :=
      interval (by decide +kernel) (fun _ lo hi =>
        ⟨le_trans (by decide) lo, hi.trans_le (by decide +kernel)⟩)
    exact same.mapped span (kept.mapped (high (by decide) (by decide +kernel))
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (unchanged.mapped span dropMessage.2))

end BtcLean.Impl.ISA.X86.EngineWitness.Push
