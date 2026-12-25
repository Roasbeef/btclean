import BtcLean.Impl.ISA.RV64.CoreHelperBody
import BtcLean.Impl.ISA.RV64.CoreHelperMemory
import BtcLean.Impl.ISA.RV64.CoreHelperScript
import BtcLean.Impl.ISA.RV64.CoreOperand

/-!
  # The encoding decision of RV64 EvalChecksig

  The helper asks for the signature rule and the public key rule. The
  first one can stop the script. The second one always passes, because the
  consensus rules do not restrict public keys here.

  Checked claims:
  * The checker is asked exactly if the reference encoding rule passes.
  * Otherwise the status word becomes SIG_DER and the result is zero.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {data ptr : Word} {mine : List (Word × Nat)} {k cap : Nat} {E : HelperCall}
  {u : State} {post : State → Prop} {code sig : List UInt8}

/-- From the script code to the checker or to the refusal. -/
theorem encodingRules (ses : Session p H lib S base E.cell)
    (frame : StackFrame S 65536 240 E.sp)
    (h : HelperMemory H S base mine k E data cap code u.mem)
    (pc : u.pc = helperEntry + 484) (hold : HelperHold E u.regs)
    (operand : Operand p H S base E.sig ptr sig) (small : sig.length ≤ 520)
    (nonzero : E.err ≠ 0) (write : DataAccess p.writable E.err 4) (own : H.Owned base E.err 4)
    (away : Apart S (E.err, 4)) (guard : Apart (E.err, 4) (E.cell, 8))
    (slot : Apart (E.err, 4) (guardSlot, 8))
    (pass : checkSignatureEncoding E.flags sig = .ok () → ∀ v, v.pc = helperEntry + 508 →
      HelperHold E v.regs → v.regs 10 = 1 → HelperMemory H S base mine k E data cap code v.mem →
      Served p lib post v)
    (refuse : checkSignatureEncoding E.flags sig = .error .sigDer → ∀ v,
      v.pc = helperEntry + 432 → (∀ w ∈ E.live, w.1 ≠ 8 → v.regs w.1 = w.2) → v.regs 8 = 0 →
      HelperMemory H S (storeLE 4 base E.err 23) mine k E data cap code v.mem →
      Served p lib post v) : Served p lib post u := by
  have split (n : Word) : E.sp - n + n = E.sp := BitVec.sub_add_cancel E.sp n
  have inner : StackFrame S 4096 96 (E.sp - 96#64) :=
    frame.callee (split 96#64).symm (by decide) (by decide) (by decide)
  have inner2 : StackFrame S 4096 32 (E.sp - 32#64) :=
    frame.callee (split 32#64).symm (by decide) (by decide) (by decide)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, call, one, two, three⟩ := bodySignature (ses.code h.work) hold
  have mem1 := call.mem
  have h1 := mem1.symm ▸ h
  rw [← split 96#64] at call
  obtain ⟨v, path2, site, heap, keep, state⟩ := signatureRule ses inner h1.work call (by decide)
    one two three operand.read operand.even (operand.away.mono inner.inside).reads
    (operand.begin h1.work) (operand.finish h1.work) small operand.readData
    (operand.awayData.mono inner.inside).reads (operand.contents h1.work) nonzero write
    (away.mono inner.inside).symm.reads guard.reads slot.reads
  rw [split] at site
  have eq (z o : Word) : E.sp - z + o = E.sp + (o - z) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-z), ← BitVec.sub_eq_add_neg]
  have h2 : HelperMemory H S base mine k E data cap code heap := by
    refine h1.stores (os := [(18446744073709551496#64, 24), (18446744073709551544#64, 72)]) frame
      ?_ (by decide) (by decide) (by decide)
    simpa only [spots, List.map_cons, List.map_nil, eq, BitVec.reduceSub] using keep
  have hold2 := hold.back site
  rcases state with ⟨good, bit, mem⟩ | ⟨bad, bit, mem⟩
  · rw [← mem] at h2
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨rfl, -, -⟩ := site
    dsimp only at *
    obtain ⟨w, path3, call2, mask2⟩ := bodyKey (ses.code h2.work) hold2 bit
    have mem2 := call2.mem
    rw [← mem2] at h2
    rw [← split 32#64] at call2
    obtain ⟨x, path4, site, bit2, keep2⟩ := publicKeyRule (ses.code h2.work) (inner2.room ses)
      (inner2.seen ses h2.work) call2 (by decide) mask2
    rw [split] at site
    have h3 : HelperMemory H S base mine k E data cap code x.mem := by
      refine h2.stores (os := [(18446744073709551592#64, 8), (18446744073709551608#64, 8)]) frame
        ?_ (by decide) (by decide) (by decide)
      simpa only [spots, List.map_cons, List.map_nil, eq, BitVec.reduceSub] using keep2
    exact .code path (.code path2 (.code path3 (.code path4
      (pass good x site.pc (hold2.back site) bit2 h3))))
  · have h3 : HelperMemory H S (storeLE 4 base E.err 23) mine k E data cap code v.mem := by
      rw [mem]
      exact h2.poke frame own away guard
    have ses2 := ses.poke (x := 23) own write.2 slot
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨rfl, -, -⟩ := site
    dsimp only at *
    obtain ⟨w, path3, pc, same, zero, mem2⟩ := bodyRefuse (ses2.code h3.work) bit
    refine .code path (.code path2 (.code path3 (refuse bad w pc (fun w mem ne => ?_) zero
      (mem2 ▸ h3))))
    refine (same w.1 ?_ ne).trans (hold2 w mem)
    simp only [HelperCall.live, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [helperKept]

end BtcLean.Impl.ISA.RV64.CoreSpend
