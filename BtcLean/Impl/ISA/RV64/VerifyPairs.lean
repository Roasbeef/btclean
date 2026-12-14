import BtcLean.Impl.ISA.RV64.VerifyData

/-!
  # The two execution data initializations in RV64 VerifyScript

  Each pair follows the checked PLT stub twice. The resolved function
  can change caller-saved registers and use the reserved child frame.

  Checked claims:
  * The first pair of fills reaches the scriptSig evaluation.
  * The second pair reaches the scriptPubKey evaluation.
  * Each pair preserves the work stacks and caller saves, and records
    the two external calls in order.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory}
  {bias sp guard canary err fn : Word} {s : State} {response : State → Option State}

/-- The verifier, imported stub and stack permissions needed between
interpreter calls. The two frames share no bytes. -/
structure Context (p : Permissions) (m : Memory) (bias sp err fn : Word) : Prop where
  /-- The caller's entry range is loaded. -/
  text : Text.Mapped (bias + coreRV64VerifyScriptBase) part m
  /-- The entry range can be fetched. -/
  exec : TextAccess p (bias + coreRV64VerifyScriptBase) part.size
  /-- The entry range avoids all writes. -/
  safe : Outside sp err (bias + coreRV64VerifyScriptBase) part.size
  /-- The dynamic function binding is resolved. -/
  library : Import p m bias sp err fn
  /-- The verifier can read its frame. -/
  read : Span p.readable sp 720
  /-- The verifier can write its frame. -/
  write : Span p.writable sp 720
  /-- The call boundary satisfies the RV64 ABI. -/
  aligned : sp.toNat % 16 = 0
  /-- The callee may read its frame. -/
  readChild : Span p.readable (child sp) 1744
  /-- The callee may write its frame. -/
  writeChild : Span p.writable (child sp) 1744

/-- Calls start with an eight-byte aligned verifier frame. -/
theorem Context.words (h : Context p m bias sp err fn) : sp.toNat % 8 = 0 := by
  have := h.aligned
  omega

/-- The code and slot binding survive a call inside the verifier's footprint. -/
theorem Context.after (h : Context p m bias sp err fn) (kept : Preserved sp err m heap) :
    Context p heap bias sp err fn :=
  { h with text := kept.mapped h.safe h.text, library := h.library.after kept }

/-- Initialize the first execution data object and pass the input
script to the linked interpreter with the empty work stack. -/
theorem prepareSig (ctx : Context p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (fill : Fill (bias + coreRV64VerifyScriptBase) sp guard r 168 217 s)
    (saved : Saved s.mem sp canary r) :
    ∃ t, Memset.Via p fn response [sp + 217, sp + 258] s t ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 t ∧
      t.regs 18 = s.regs 18 ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      Intact r sp canary s.mem t.mem := by
  obtain ⟨⟨pc, regs, mem⟩, one, dest, live, _, w1, b1, frame, headers, saved'⟩ :=
    invoke ctx.library runtime ctx.write ctx.aligned ctx.readChild ctx.writeChild
      ctx.exec.1 (by decide) (by decide) (by decide) fill saved
  dsimp only at dest live w1 b1 frame headers saved'
  subst pc
  obtain ⟨u, setup, request, ptr, w2, b2, more, intact⟩ :=
    secondFill (ctx.after frame).text ctx.write ctx.words live headers saved' ctx.exec
  have before := frame.trans more
  obtain ⟨⟨addr, rs, heap⟩, two, loc, held, reg, w3, b3, writes, empty, stable⟩ :=
    invoke (ctx.after before).library runtime ctx.write ctx.aligned ctx.readChild ctx.writeChild
      ctx.exec.1 (by decide) (by decide) (by decide) request intact
  dsimp only at loc held reg w3 b3 writes empty stable
  subst addr
  have last := before.trans writes
  obtain ⟨t, step, args, w4, b4, final, vectors, saves⟩ :=
    firstEval (ctx.after last).text ctx.write ctx.words held empty stable
      (reg.trans ptr) ctx.exec
  have calls := one.append (Memset.Via.prepend setup two)
  have tail : Memset.Via p fn response [] _ _ := step
  exact ⟨t, calls.append tail, args, w4.trans (w3.trans (w2.trans w1)),
    b4.trans (b3.trans (b2.trans b1)), last.trans final, vectors, saves⟩

/-- Initialize the second execution data object and pass the spent output
script to the linked interpreter with the empty work stack. -/
theorem preparePk (ctx : Context p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (fill : Fill (bias + coreRV64VerifyScriptBase) sp guard r 276 345 s)
    (pointer : s.regs 26 = sp + 56) (saved : Saved s.mem sp canary r) :
    ∃ t, Memset.Via p fn response [sp + 345, sp + 386] s t ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 t ∧
      t.regs 18 = s.regs 18 ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      Intact r sp canary s.mem t.mem := by
  obtain ⟨⟨pc, regs, mem⟩, one, dest, live, kept, w1, b1, frame, headers, saved'⟩ :=
    invoke ctx.library runtime ctx.write ctx.aligned ctx.readChild ctx.writeChild
      ctx.exec.1 (by decide) (by decide) (by decide) fill saved
  dsimp only at dest live kept w1 b1 frame headers saved'
  subst pc
  obtain ⟨u, setup, request, ptr, w2, b2, more, intact⟩ :=
    fourthFill (ctx.after frame).text ctx.write ctx.words live headers saved'
      (kept.trans pointer) ctx.exec
  have before := frame.trans more
  obtain ⟨⟨addr, rs, heap⟩, two, loc, held, reg, w3, b3, writes, empty, stable⟩ :=
    invoke (ctx.after before).library runtime ctx.write ctx.aligned ctx.readChild ctx.writeChild
      ctx.exec.1 (by decide) (by decide) (by decide) request intact
  dsimp only at loc held reg w3 b3 writes empty stable
  subst addr
  have last := before.trans writes
  obtain ⟨t, step, args, w4, b4, final, vectors, saves⟩ :=
    secondEval (ctx.after last).text ctx.write ctx.words held empty stable
      (reg.trans ptr) ctx.exec
  have calls := one.append (Memset.Via.prepend setup two)
  have tail : Memset.Via p fn response [] _ _ := step
  exact ⟨t, calls.append tail, args, w4.trans (w3.trans (w2.trans w1)),
    b4.trans (b3.trans (b2.trans b1)), last.trans final, vectors, saves⟩

/-- Initializing the second execution data object passes the spent
output script to the interpreter without changing either vector. -/
theorem preparePkKeeping (ctx : Context p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (fill : FillArgs (bias + coreRV64VerifyScriptBase) sp guard r 276 345 s)
    (pointer : s.regs 26 = sp + 56) (saved : Saved s.mem sp canary r) :
    ∃ t, Memset.Via p fn response [sp + 345, sp + 386] s t ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 t ∧
      t.regs 18 = s.regs 18 ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      Written r sp canary s.mem t.mem := by
  obtain ⟨⟨pc, regs, mem⟩, one, dest, live, kept, w1, b1, frame, headers, saved'⟩ :=
    invokeKeeping ctx.library runtime ctx.write ctx.aligned ctx.readChild ctx.writeChild
      ctx.exec.1 (by decide) (by decide) (by decide) fill saved
  dsimp only at dest live kept w1 b1 frame headers saved'
  subst pc
  obtain ⟨u, setup, request, ptr, w2, b2, more, during, intact⟩ :=
    fourthFillKeeping (ctx.after frame).text ctx.write ctx.words live saved'
      (kept.trans pointer) ctx.exec
  have before := frame.trans more
  obtain ⟨⟨addr, rs, heap⟩, two, loc, held, reg, w3, b3, writes, afterFill, stable⟩ :=
    invokeKeeping (ctx.after before).library runtime ctx.write ctx.aligned
      ctx.readChild ctx.writeChild ctx.exec.1 (by decide) (by decide) (by decide) request intact
  dsimp only at loc held reg w3 b3 writes afterFill stable
  subst addr
  have last := before.trans writes
  obtain ⟨t, step, args, w4, b4, final, vectors, saves⟩ :=
    secondEvalKeeping (ctx.after last).text ctx.write ctx.words held stable
      (reg.trans ptr) ctx.exec
  have calls := one.append (Memset.Via.prepend setup two)
  have tail : Memset.Via p fn response [] _ _ := step
  exact ⟨t, calls.append tail, args, w4.trans (w3.trans (w2.trans w1)),
    b4.trans (b3.trans (b2.trans b1)), last.trans final,
    headers.trans (during.trans (afterFill.trans vectors)), saves⟩

end BtcLean.Impl.ISA.RV64.Verify
