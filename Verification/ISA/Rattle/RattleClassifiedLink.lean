import RattleFirstCall
import RattleEncodingRequest
import BtcLean.Script.Spend.Reconcile

/-!
  # Recovering the fault from the actual pushed link

  The independent checker starts with the same method entry, reads
  the measured bytes and follows the classifier to its selected CALL.
  Each of the fifteen sites pushes a distinct continuation address.

  Checked claims:
  * The classified path calls the helper with the selected link.
  * Every first request from this input has that same fault.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend (DerFailure btcdFlagArgument_der btcdFlagArgument_stored)
open BtcLean.Impl.ISA.Spend.DerFailure (classify)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {p : RV64.Permissions} {u c z : State} {sp : Word}
  {flags : BtcLean.Script.Flags} {sig : List UInt8} {fault : DerFailure}

private theorem classified_entry (h : EncodingInput p u sp flags sig)
    (on : flags.derSig = true) (bound : sig.length ≤ 520) :
    ∃ z, CheckedTrace p u z ∧
      z.pc = btcdAMD64CheckSignatureEncodingBase + derOffset (classify sig) ∧ z.regs 4 = sp := by
  have site : EncodingSite btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding
      1313 := .inl ⟨rfl, rfl, rfl⟩
  obtain ⟨b, load, pc, stack, value, _, ptr, count, _, _, _, _, _, _, heap⟩ :=
    site.load h.mapped h.ex h.write h.guard h.room h.pc h.top h.receiver h.loaded h.apart
  rw [btcdFlagArgument_stored] at value
  obtain ⟨_, v, route, branch, regs, _, same⟩ :=
    signatureLength (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (Eval.preserve load h.mapped h.ex) h.ex
      (by rw [value]; exact (btcdFlagArgument_der flags).2.trans on)
      (count.trans h.size) (by rw [List.length_dropLast]; omega)
  rw [← pc] at route
  rw [List.length_dropLast] at branch
  have path := load.trans route
  have rsp : v.regs 4 = sp := by rw [regs, stack]
  unfold DerFailure.classify
  split
  · rename_i short
    rw [ite_eq_left short] at branch
    exact ⟨v, path, branch, rsp⟩
  rename_i lo
  rw [ite_eq_right lo] at branch
  split
  · rename_i long
    rw [ite_eq_left long] at branch
    exact ⟨v, path, branch, rsp⟩
  rename_i hi
  rw [ite_eq_right hi] at branch
  have bytes : DerInput p v.mem (v.regs 3) sig := by
    rw [same, heap, regs, ptr]
    intro j hj
    have lt : j < sig.length := by omega
    refine ⟨h.payload.access.field j 1 (by omega), ?_⟩
    rw [Btcd.RiscV.readByte, h.payload.source j lt]
    apply BitVec.eq_of_toNat_eq
    simp [word, DerFailure.value, List.getD, lt]
  obtain ⟨_, z, trace, endAt, top, _⟩ :=
    checkDerBody (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve path h.mapped h.ex) h.ex bytes (by omega) (by omega)
      (by rw [regs, count, h.size, List.length_dropLast])
  rw [← branch] at trace
  exact ⟨z, path.trans trace, endAt, top.trans rsp⟩

private theorem classified_call
    (h : EncodingInput p u valueFrame flags sig)
    (on : flags.derSig = true) (bound : sig.length ≤ 520)
    (bad : classify sig = some fault) (write : UserSpan p.writable derSlot 48) :
    ∃ c, CheckedTrace p u c ∧ c.pc = btcdAMD64ConvTBase ∧
      readLE c.mem (c.regs 4) 8 = btcdAMD64CheckSignatureEncodingBase + derLink fault := by
  obtain ⟨z, trace, pc, stack⟩ := classified_entry h on bound
  rw [bad] at pc
  obtain ⟨_, c, call, target, top, _, _, _, _, _, _, _, stores⟩ :=
    derBox (r := z.regs) (f := z.flags) (fs := z.fsBase) fault
      (Eval.preserve trace h.mapped h.ex) h.ex write stack
  rw [← pc] at call
  exact ⟨c, trace.trans call, target, by rw [top, stores, Scan.read_eight]⟩

private def identify (link : Word) : Option DerFailure :=
  let all : List DerFailure :=
    [.tooShort, .tooLong, .sequenceTag, .sequenceLength, .missingSTag, .missingSLength,
     .totalLength, .rTag, .emptyR, .negativeR, .paddedR, .sTag, .emptyS, .negativeS, .paddedS]
  all.find? (fun fault => link == btcdAMD64CheckSignatureEncodingBase + derLink fault)

private theorem identify_link (fault : DerFailure) :
    identify (btcdAMD64CheckSignatureEncodingBase + derLink fault) = some fault := by
  cases fault <;> decide +kernel

/-- The first CALL's pushed link identifies exactly the malformed
field selected by the independent classifier on the actual input. -/
theorem first_call_fault
    (h : EncodingInput permissions u valueFrame flags sig)
    (bound : sig.length ≤ 520) (bad : checkSignatureEncoding flags sig = .error .sigDer)
    (trace : CheckedTrace (callee permissions btcdAMD64ConvTBase) u c)
    (box : DerBoxCall fault z c) :
    classify sig = some fault := by
  unfold checkSignatureEncoding at bad
  split at bad
  case isFalse => contradiction
  rename_i failed
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at failed
  cases selected : classify sig with
  | none =>
    have pass := (DerFailure.classify_none_iff sig).mp selected
    rw [BtcLean.Script.isValidSignatureEncoding_eq_der] at failed
    exact Bool.noConfusion (pass.symm.trans failed.2)
  | some expected =>
    obtain ⟨other, steps, target, link⟩ :=
      classified_call h.until failed.1.1 bound selected (writable (by decide) (by decide))
    cases first_call_unique trace steps box.pc target
    have eq := congrArg identify (link.symm.trans box.link)
    rwa [identify_link, identify_link] at eq

#assert_axioms first_call_fault

end BtcLean.Impl.ISA.X86.Rattle
