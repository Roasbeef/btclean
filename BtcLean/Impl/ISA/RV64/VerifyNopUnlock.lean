import BtcLean.Impl.ISA.RV64.EvalNops
import BtcLean.Impl.ISA.RV64.VerifyCountData

/-!
  # A successful nonempty scriptSig before the locking script on RV64

  The first interpreter borrows its own frame and the reader frame.
  On return, both stack headers are still empty. The verifier can
  therefore take either P2SH branch without allocating a copy.

  Checked claims:
  * A scriptSig of 1 through 201 OP_NOPs reaches scriptPubKey with
    the original witness pointer selection and P2SH bit.
  * The verifier uses exactly four resolved zero fills to reach
    the second interpreter entry.
  * Saved registers and reads outside the three frames and optional
    status survive the first call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary data stop : Word} {count : Nat}
  {response : State → Option State}

/-- The reader cannot overwrite an initialized interpreter static.
The guard and its indirection are already protected by the reader's
own entry requirements. -/
def StaticSafe (eval sp : Word) : Prop :=
  ∀ off ∈ ([0x6c8178, 0x6c8188, 0x6c8198, 0x6c81a0] : List Word),
    DisjointRead (child sp + -112) 112 (eval + off) 1

/-- The first interpreter and reader preserve the loaded interpreter
code, helper, static guards, canary and output permissions. -/
theorem Environment.afterReader {s t : State} {base err : Word}
    (h : Environment p m base sp err guard canary)
    (prior : Preserved sp err m s.mem) (trace : CheckedTrace p s t)
    (safe : StaticSafe base sp)
    (slot : DisjointRead (child sp + -112) 112 (base + 0x6bba48#64) 8)
    (key : DisjointRead (child sp + -112) 112 guard 8)
    (kept : ∀ a n, Outside sp err a n → DisjointRead (child sp + -112) 112 a n →
      readLE t.mem a n = readLE m a n) : Environment p t.mem base sp err guard canary := by
  have entry := h.after prior
  have init {off : Word} (member : off ∈ ([0x6c8178, 0x6c8188, 0x6c8198, 0x6c81a0] : List Word))
      (old : Eval.Initialized p m (child sp) (base + off)) :
      Eval.Initialized p t.mem (child sp) (base + off) :=
    ⟨old.1, old.2.1, fun eq => old.2.2
      ((kept _ _ (h.statics _ member) (safe _ member)).symm.trans eq)⟩
  refine ⟨?_, h.text, h.helper, h.statics,
    ⟨h.ptr.1, (kept _ _ h.ptr.2.2 slot).trans h.ptr.2.1, h.ptr.2.2⟩,
    ⟨h.value.1, (kept _ _ h.value.2.2 key).trans h.value.2.1, h.value.2.2⟩, h.status⟩
  exact ⟨trace.mapped entry.warm.text h.warm.exec.2, h.warm.exec, h.warm.safe,
    trace.mapped entry.warm.guard h.warm.guardEx.2, h.warm.guardEx, h.warm.guardSafe,
    init (by decide) h.warm.zero, init (by decide) h.warm.one,
    init (by decide) h.warm.no, init (by decide) h.warm.yes⟩

/-- After a legal nonempty OP_NOP unlocking script, the pinned
verifier starts the locking script with empty stacks and the original
witness and P2SH selection. Only the verifier, interpreter and
reader frames and the optional status field can have changed. -/
theorem reachPkNops (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop (List.replicate (count + 1) 97))
    (limit : count < 201) (readable : Span p.readable data (count + 1))
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (slot : DisjointRead (child sp + -112) 112 (bias + coreRV64MemsetSlot) 8)
    (statics : StaticSafe (bias + coreRV64EvalScriptBase) sp)
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15)) :
    ∃ u, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = r 13 &&& 1 ∧ Stacks sp u.mem ∧ Saved u.mem sp canary r ∧
      Context p u.mem bias sp (r 15) fn ∧
      Environment p u.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
      ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
        readLE u.mem a n = readLE m a n := by
  obtain ⟨s, path, call, chosen, intact⟩ :=
    reachSigWithWitness loaded frames env runtime ready stack off
  have ⟨target, ret, dst, object, _, _, _, record, err, vector, live⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl record, err⟩
  have prog := unlock.programAt loaded frames env call (by decide) fields intact.1
  have inputs := constants.inputsAt (s := s) frames env dst fields intact
  have done := Eval.returns_nops prog inputs (object.symm ▸ apart) readable limit
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  rw [entry] at done
  obtain ⟨before, t, body, _, step, pc, restored, yes, heap, frame, status⟩ := done
  have trace : CheckedTrace p s t := body.tail step
  obtain ⟨headers, saved, keep⟩ := readerFrameAt (code := 0) env fields intact frame status
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  have back : Back (bias + coreRV64VerifyScriptBase) sp guard canary r t.mem 224 t := by
    refine ⟨pc.trans ret, yes, s10.trans vector, ?_, fun _ _ _ => rfl, headers, saved⟩
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using live
  have ctx := (loaded.context frames).after intact.1
  have lib := ctx.library
  have next : Context p t.mem bias sp (r 15) fn :=
    { ctx with text := trace.mapped ctx.text ctx.exec.2
               library := { lib with text := trace.mapped lib.text lib.exec.2
                                     resolved := (keep _ _ lib.stable slot).trans
                                       loaded.2.2.2.resolved } }
  obtain ⟨v, copy, fill, ptr, w2, bit, kept, stable⟩ :=
    thirdFill next.text next.safe.1 next.read next.write next.words back next.exec
  obtain ⟨u, second, args, w3, flag, effects, finalHeaders, finalSaved⟩ :=
    preparePk (next.after kept) runtime fill ptr stable
  have warmed := env.afterReader intact.1 trace statics prog.reader.cell.2.2
    prog.reader.key.2.1 keep
  have first : Memset.Via p fn response [] s t := trace
  exact ⟨u, path.append (first.append (Memset.Via.prepend copy second)), args,
    w3.trans (w2.trans (s2.trans chosen)), flag.trans bit, finalHeaders, finalSaved,
    next.after (kept.trans effects), warmed.after (kept.trans effects),
    fun a n safe lower => ((kept.trans effects) a n safe).trans (keep a n safe lower)⟩

end BtcLean.Impl.ISA.RV64.Verify
