import BtcLean.Impl.ISA.RV64.EngineWitnessPush
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroReadback

/-!
  # RV64 readbacks for a direct push followed by PUSHDATA1

  The two items share the caller's backing array. The first slice
  begins at offset one and the second begins at offset four.
  The deterministic response copies the ignored DropN error.

  Checked claims:
  * The checked dispatches store both slice headers and payloads
    at the final Step depth check, before PopBool.
  * The accepting execution reaches convT with the 24-byte type,
    the three error words and all 46 fixture message bytes.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768
open BtcLean.Impl.ISA.RV64.Execute

/-- After the second dispatch the two slots contain pointers to the
zero byte and the true byte. Their residual capacities are four and
one, and the tokenizer is at byte five with opcode index one. -/
theorem slots :
    ∃ s t, Returned permissions live respond old (window 0) (window 1) (window 2)
      (window 3) regs memory entry.script 0 entry.cap s ∧
      CheckedTrace permissions (invoke s 0x5000) t ∧
      PushAfter live memory old (window 0) (window 2) 0x5000 (regs 27) (regs 10) 1
        PushExample.bytes 5 5 2 1 0 t ∧
      SliceAt t.mem (window 2) 0x1001 1 4 ∧ t.mem 0x1001 = 0 ∧
      SliceAt t.mem (window 2 + 24) 0x1004 1 1 ∧ t.mem 0x1004 = 1 := by
  obtain ⟨vm, pair, main, alt, s, ret, _⟩ := accepted
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  obtain ⟨env, _, _, _, _, stack, _, away, free, parser, _, ctx, length, _, _, _, _,
    images, code, dispatch, table, _, _, _, sites⟩ := machine
  obtain ⟨frame, array, _⟩ := sites _ _ _ _ s ret
  obtain ⟨t, path, done, items⟩ :=
    executePushSequence ret env images parser ctx code dispatch table stack free away frame
      array rfl length rfl (by decide) (by decide) PushExample.seq (by decide) 0x5000
  have direct := items 0 (by decide)
  have prefixed := items 1 (by decide)
  exact ⟨s, t, ret, path, done, direct.1, direct.2.1 0 (by decide), prefixed.1,
    prefixed.2.1 0 (by decide)⟩

private theorem fixed {a b : State} (path : CheckedTrace permissions a b) :
    Tokenizer.Keeps (fun x => 0x400000 ≤ x.toNat ∧ x.toNat < 0x1000000) a.mem b.mem := by
  intro x hx
  apply path.frame
  unfold permissions
  dsimp only
  omega

/-- The checked accepting run reaches the linked DropN conversion
with its type size, local error and full fixture text. The responder
copies all three words and Execute returns nil at depth one. -/
theorem dropReadbacks :
    ∃ s last t,
      Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
        regs memory entry.script 0 entry.cap s ∧
      ZeroNop.Conversion (btcdRV64DropNBase + 82) 28 0x5b0457 46 dropText (invoke s 0x5000) last ∧
      (∃ k, fetch last = some (.jalr 0 1 0, k)) ∧ CheckedStep permissions last t ∧
      PushReturned live memory old (window 0) 0x5000 (regs 27) 1 true t := by
  obtain ⟨vm, pair, main, alt, s, ret, _, last, t, decoded, step, ok, path⟩ := accepted
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  rw [ite_eq_left rfl] at path
  obtain ⟨call, back, trace, pc, _, _, link, typ, _, value, reply, _, copy, tail⟩ := path
  refine ⟨s, last, t, ret, ⟨call, back, trace, pc, link, ?_, ?_, value, dropMessage.1,
    ?_, reply, copy.fields value, tail⟩, decoded, step, ok⟩
  all_goals
    obtain ⟨_, _, _, _, success⟩ := ret
    have kept := (returnedFrame success).kept
    have same : Tokenizer.Keeps (fun x => 0x400000 ≤ x.toNat ∧ x.toNat < 0x1000000)
        s.mem call.mem := fixed (a := invoke s 0x5000) trace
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

end BtcLean.Impl.ISA.RV64.EngineWitness.Push
