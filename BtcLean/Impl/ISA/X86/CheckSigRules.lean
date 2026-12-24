import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CheckSigBody
import BtcLean.Impl.ISA.X86.CheckSigKeyEncoding
import BtcLean.Impl.ISA.X86.CheckSigSigEncoding

/-!
  # The encoding decision of x86-64 EvalChecksig

  The helper asks for the signature rule and the public key rule. The
  first one can stop the script. The second one always passes, because the
  consensus rules do not restrict public keys here.

  Checked claims:
  * The checker is asked exactly if the reference encoding rule passes.
  * Otherwise the status word becomes SIG_DER and the result is zero.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp checker data ptr err vecSig a x : Word}
  {mine : List (Word × Nat)} {k cap n : Nat} {g q : Nat → Word} {u : State} {post : State → Prop}
  {code sig : List UInt8} {flags : Script.Flags}

/-- A store to a variable of the caller moves the start of the session. -/
theorem Session.poke (h : Session p H lib S base fs) (own : H.Owned base a n)
    (write : UserSpan p.writable a n) : Session p H lib S (storeLE n base a x) fs :=
  ⟨h.cover, h.linked.changes storeLE_changes (by simpa using write), h.read, h.write, h.tls,
    fun i lt => (Heap.same_store own).1 ▸ h.guard i lt, h.away⟩

/-- The helper's record moves with it. -/
theorem HelperMemory.poke (h : HelperMemory H S base mine k g sp fs checker data cap code m)
    (frame : StackFrame S 65536 184 sp) (own : H.Owned base a n) (away : Apart S (a, n))
    (guard : Apart (a, n) (fs + 40#64, 8)) :
    HelperMemory H S (storeLE n base a x) mine k g sp fs checker data cap code
      (storeLE n m a x) := by
  have own2 : H.Owned m a n := fun i lt => h.work.old (own i lt)
  have keep : Changes [(a, n)] m (storeLE n m a x) := storeLE_changes
  have side (o : Word) (j : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + j ≤ 65536 + 184) :
      Apart (a, n) (sp + o, j) := away.symm.mono_right (frame.slot o j fit)
  have zero := side 0 8 (by decide)
  rw [show sp + (0 : Word) = sp from BitVec.add_zero sp] at zero
  have beside : ∀ r ∈ [(a, n)], Beside sp data cap r := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨zero, side _ _ (by decide), side _ _ (by decide), fun b mem =>
      (h.work.foreign own (List.mem_append_left _ mem)).symm⟩
  have value : readLE (storeLE n base a x) (fs + 40#64) 8 = readLE base (fs + 40#64) 8 :=
    storeLE_changes.read (Clear.apart (r := (fs + 40#64, 8)) (by simpa using guard))
  have keeps : H.Keeps [(a, n)] m (storeLE n m a x) := .changes keep (by simpa using own2)
  obtain ⟨check, saved⟩ := h.keeps frame keeps
    (Clear.apart (r := (sp, 8)) fun r mem => (beside r mem).low)
    (Clear.apart (r := (sp + 120#64, 64)) fun r mem => (beside r mem).high)
  exact ⟨h.work.poke own, script_keeps h.work h.script (frame.slot 48 32 (by decide))
    (fun b mem => List.mem_append_left _ mem) keeps (fun r mem => (beside r mem).object)
    fun r mem => (beside r mem).block, check, value ▸ saved⟩

/-- From the script code to the checker or to the refusal. -/
theorem encodingRules (ses : Session p H lib S base fs) (frame : StackFrame S 65536 184 sp)
    (room : Room p sp) (h : HelperMemory H S base mine k g sp fs checker data cap code u.mem)
    (site : CallSite sp fs q (here + 648) u) (mask : q 13 = Eval.Consensus.argument flags)
    (vec : q 5 = vecSig) (status : q 14 = err) (operand : Operand p H S base vecSig ptr sig)
    (small : sig.length ≤ 520) (nonzero : err ≠ 0) (write : UserSpan p.writable err 4)
    (own : H.Owned base err 4) (away : Apart S (err, 4)) (guard : Apart (err, 4) (fs + 40#64, 8))
    (pass : checkSignatureEncoding flags sig = .ok () → ∀ v, CallSite sp fs q (here + 693) v →
      HelperMemory H S base mine k g sp fs checker data cap code v.mem →
      v.mem (sp + 8#64) = 1 → Served p lib post v)
    (refuse : checkSignatureEncoding flags sig = .error .sigDer → ∀ v,
      CallSite sp fs q (here + 594) v → v.regs 0 = 0 →
      HelperMemory H S (storeLE 4 base err 23) mine k g sp fs checker data cap code v.mem →
      Served p lib post v) : Served p lib post u := by
  have linked := ses.code h.work
  have split (n : Word) : sp - n + n = sp := BitVec.sub_add_cancel sp n
  have inner : StackFrame S 4112 96 (sp - 96#64) :=
    frame.callee (split 96#64).symm (by decide) (by decide) (by decide)
  have inner2 : StackFrame S 4112 32 (sp - 32#64) :=
    frame.callee (split 32#64).symm (by decide) (by decide) (by decide)
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, call, one, two, three⟩ := bodySignature (f := f) (fs := fs0) linked room top
    ((kept 13 (by simp [calleeSaved])).trans mask) ((kept 5 (by simp [calleeSaved])).trans vec)
    ((kept 14 (by simp [calleeSaved])).trans status)
  have df1 := path.direction.trans df
  have link := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have h1 := h.stores frame link (by decide) (by decide) (by decide) (by decide)
  rw [← split 96#64] at call
  have work1 := h1.work
  obtain ⟨v, path2, site, heap, keep, state⟩ := signatureRule (sp := sp - 96#64)
    (ses.code work1) (inner.room ses (by decide)) call df1 (by decide) ses.tls (inner.guard ses)
    one two three operand.read (operand.away.mono inner.inside).reads (operand.begin work1)
    (operand.finish work1) small operand.readData (operand.awayData.mono inner.inside).reads
    (operand.contents work1) nonzero write (away.mono inner.inside).symm.reads guard.reads
  rw [split] at site
  have eq (z o : Word) : sp - z + o = sp + (o - z) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-z), ← BitVec.sub_eq_add_neg]
  have h2 : HelperMemory H S base mine k g sp fs0 checker data cap code heap := by
    refine h1.stores (os := [(18446744073709551496#64, 8), (18446744073709551512#64, 8),
      (18446744073709551544#64, 8), (18446744073709551560#64, 48)]) frame ?_
      (by decide) (by decide) (by decide) (by decide)
    simpa only [spots, List.map_cons, List.map_nil, eq, BitVec.reduceSub] using keep
  rcases state with ⟨good, bit, mem⟩ | ⟨bad, bit, mem⟩
  · rw [← mem] at h2
    have linked2 := ses.code h2.work
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
    dsimp only at *
    obtain ⟨-, w, path3, call2, mask2⟩ := bodyKey (f := f2) (fs := fs2) linked2 room top2
      (((kept2 13 (by simp [calleeSaved])).trans (kept 13 (by simp [calleeSaved]))).trans mask) bit
    have df3 := path3.direction.trans df2
    have link2 := call2.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
    have h3 := h2.stores frame link2 (by decide) (by decide) (by decide) (by decide)
    rw [← split 32#64] at call2
    obtain ⟨x, path4, site, bit2, keep2⟩ := publicKeyRule (sp := sp - 32#64)
      (ses.code h3.work) (inner2.room ses (by decide)) call2 df3 (by decide) ses.tls
      (inner2.guard ses) mask2
    rw [split] at site
    have h4 : HelperMemory H S base mine k g sp fs2 checker data cap code x.mem := by
      refine h3.stores (os := [(18446744073709551592#64, 8)]) frame ?_
        (by decide) (by decide) (by decide) (by decide)
      simpa only [spots, List.map_cons, List.map_nil, eq, BitVec.reduceSub] using keep2
    have linked3 := ses.code h4.work
    obtain ⟨pc, r3, f3, m3, fs3⟩ := x
    obtain ⟨rfl, top3, kept3, rfl, df4⟩ := site
    dsimp only at *
    obtain ⟨-, y, path5, pc, tls, regs, mem2⟩ := bodyPass (f := f3) (fs := fs3) linked3 room top3
      bit2
    have h5 : HelperMemory H S base mine k g sp fs3 checker data cap code y.mem := by
      refine h4.stores (os := [(8, 1)]) frame ?_ (by decide) (by decide) (by decide) (by decide)
      rw [mem2]
      exact storeLE_changes
    refine .code path (.code path2 (.code path3 (.code path4 (.code path5
      (pass good y ⟨pc, by rw [regs]; exact top3, fun j mem => ?_, tls,
        path5.direction.trans df4⟩ h5 ?_)))))
    · rw [regs]
      exact ((kept3 j mem).trans (kept2 j mem)).trans (kept j mem)
    · rw [mem2]
      simp [storeLE]
  · have h3 := h2.poke (x := 23) frame own away guard
    rw [← mem] at h3
    have ses2 := ses.poke (x := 23) own write
    have linked2 := ses2.code h3.work
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
    dsimp only at *
    obtain ⟨-, w, path3, pc, tls, same, zero, mem2⟩ := bodyRefuse (f := f2) (fs := fs2) linked2 bit
    exact .code path (.code path2 (.code path3 (refuse bad w ⟨pc, (same 4 (by simp)).trans top2,
      fun j mem => ((same j (List.mem_cons_of_mem _ mem)).trans (kept2 j mem)).trans (kept j mem),
      tls, path3.direction.trans df2⟩ zero (mem2 ▸ h3))))

end BtcLean.Impl.ISA.X86.CheckSig
