import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.SigOps

/-!
  # The signature-operation count of a script in Core on RV64

  `CScript::GetSigOpCount` has a proof on the first machine. Here it gets the
  form that the callers in block validation use.

  Checked claims:
  * `leads_sigOpCount`: for every script below 2^31 bytes the function returns
    the low 32 bits of the specified count.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8} {accurate : Bool}

private theorem same_reader : coreRV64GetScriptOp = TokenizerImages.coreRV64GetOp := by
  delta coreRV64GetScriptOp TokenizerImages.coreRV64GetOp
  exact Eq.refl _

private theorem same_counter : coreRV64SigOpCount = TokenizerImages.coreRV64SigOps := by
  delta coreRV64SigOpCount TokenizerImages.coreRV64SigOps
  exact Eq.refl _

/-- A return of the first machine is a run of the wide one. -/
theorem leads_returns {s : State} {post : State → Prop} (h : Returns p s post) :
    Leads p lib s post := by
  obtain ⟨before, after, path, _, last, ok⟩ := h
  have whole := Trace.of (path.tail last)
  clear path last
  induction whole using Relation.ReflTransGen.head_induction_on with
  | refl => exact .done ok
  | head one _ ih => exact .step one ih

/-- Executable code is never written. -/
theorem fixed_text {a : Word} {n : Nat} (h : TextAccess p a n) : Fixed p.writable (a, n) :=
  fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact p.protectedCode _ (h.2.2 i lt)

/-- `CScript::GetSigOpCount` returns the low half of the count. A1 is the
accuracy flag. -/
theorem leads_sigOpCount (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 240#64, 240))
    (script : ScriptAt p (r 10) bytes m) (flag : r 11 = if accurate then 1 else 0) :
    Leads p lib ⟨coreRV64SigOpCountBase, r, m⟩
      (Returned ⟨coreRV64SigOpCountBase, r, m⟩ [(r 2 - 240#64, 240)] fun q _ =>
        q 10 = sx (word (sigOpCount accurate bytes))) := by
  obtain ⟨object, small, data, stored, text⟩ := script
  have shown := object.shown
  have reader := code .getScriptOp
  have counter := code .sigOpCount
  simp only [CoreBlockRV64.image, same_reader, same_counter] at reader counter
  have low : r 2 + (-128) - word 112 = r 2 - 240#64 := by
    unfold word
    bv_decide
  have clear {a : Word} {n : Nat} (fix : Fixed p.writable (a, n)) :
      Core.Count.External (r 2 + (-128)) 112 128 a n := by
    unfold Core.Count.External
    rw [low]
    exact (apart_fixed fix stack.write .refl .refl).reads
  have span {permit : Word → Prop} (h : Span permit (r 2 - 240#64) 240) :
      Span permit (r 2 + (-128)) 128 ∧ Span permit (r 2 + (-128) - word 112) 112 := by
    refine ⟨?_, ?_⟩
    · have := h.field 112 128 (by decide)
      rwa [← low, word, BitVec.sub_add_cancel] at this
    · rw [low]
      have := h.field 0 112 (by decide)
      rwa [BitVec.add_zero] at this
  have view : Core.ScriptRange m data (data + word bytes.length) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have start : 0 + TokenizerImages.coreRV64SigOpsBase = coreRV64SigOpCountBase := by decide
  have target : SigOps.target coreRV64SigOpCountBase = coreRV64GetScriptOpBase := by decide
  have slot : SigOps.slot coreRV64SigOpCountBase = guardSlot := by decide
  have aligned : (r 2 + (-128)).toNat % 8 = 0 :=
    aligned_of (o' := 18446744073709551376#64) .add (.sub (by decide)) stack.aligned (by decide)
      (by decide) (by decide)
  have run := SigOps.checked_word (perm := p) 0 r m data (data + word bytes.length) cell bytes
    accurate
  rw [start, slot] at run
  unfold SigOps.Input at run
  rw [target] at run
  replace run := run ⟨counter.1, reader.1, stored, view, clear (fixed_text counter.2),
    clear (fixed_text reader.2), clear object.fixed, clear text.given.fixed,
    clear host.guardFixed⟩ (clear host.slotFixed) host.slotValue (by decide) (even_target _ link)
    flag
  replace run := run ⟨counter.2, by rw [target]; exact reader.2,
    by rw [slot]; exact ⟨host.slot.aligned, host.slot.read⟩,
    ⟨host.guard.aligned, host.guard.read⟩, by region, by region, aligned, (span stack.read).1,
    (span stack.write).1, (span stack.read).2, (span stack.write).2⟩ text.given.shown.read
  refine (leads_returns run).mono fun t done => ?_
  obtain ⟨pc, ⟨_, h2, h3, h4, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, value,
    frame⟩ := done
  refine ⟨⟨pc, h2, fun j mem => ?_⟩, .framed frame (.head _), value⟩
  simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> assumption

/-- The inaccurate count. -/
theorem leads_looseCount (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 240#64, 240))
    (script : ScriptAt p (r 10) bytes m) (flag : r 11 = 0#64) :
    Leads p lib ⟨coreRV64SigOpCountBase, r, m⟩
      (Returned ⟨coreRV64SigOpCountBase, r, m⟩ [(r 2 - 240#64, 240)] fun q _ =>
        q 10 = sx (word (sigOpCount false bytes))) :=
  leads_sigOpCount host code link stack script flag

end BtcLean.Impl.ISA.RV64.Chain
