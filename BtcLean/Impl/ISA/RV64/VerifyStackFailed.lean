import BtcLean.Impl.ISA.RV64.VerifyOverItem
import BtcLean.Impl.ISA.RV64.VerifyStackReturn

/-!
  # An RV64 interpreter failure with a nonempty stack

  The failed interpreter has already reported the error. The
  verifier skips the truth scan and preserves that status while
  releasing all the occupied slots and the enclosing allocation.

  Checked claims:
  * Any reported interpreter error survives cleanup on the failed
    locking path, including a false result and the caller reads.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {bias fn move data stop witness : Word} {op : UInt8} {tail : List UInt8}
  {enabled empty p2sh : Bool} {u : State} {tokens : List Script.Token}

/-- A false locking return skips the top-item test even when a
nonempty main stack exists. The verifier preserves the interpreter
status and frees the occupied slots and the entire allocation. -/
theorem MainStack.failed {eval : Word}
    (view : MainStack p live t.mem sp array capacity items)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (before : Preserved sp (r 15) m s.mem)
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (ret : t.pc = s.regs 1) (restore : GetOp.Restored s.regs t.regs) (no : t.regs 10 = 0)
    (status : s.regs 16 ≠ 0 → (readLE t.mem (s.regs 16) 4).truncate 32 = code.truncate 32)
    (effects : Eval.Copy.OutsideReads live s.regs (child sp) s.mem t.mem)
    (mapped : ∀ {a image}, Text.Mapped a image s.mem → TextAccess p a image.size →
      Span live a image.size → Text.Mapped a image t.mem)
    (runtime : ∀ start, CheckedTrace p t start → start.pc = base + 380 →
      StackReleases p remaining response base sp array capacity items start) :
    ThroughStack p remaining response base sp array capacity items t
      (Returned r remaining m sp low false code) := by
  have below {a : Word} {k : Nat} (gap : DisjointRead low 144 a k) :
      DisjointRead (child sp + -112) 112 a k := by
    rw [Eval.Numeric.readerBase stack]
    exact gap.storeField 32 112 (by decide)
  have env := h.cleanup
  obtain ⟨copy, saved⟩ := frameAfterItem h.env call (env.frame.2.mono h.subset) effects
    h.copy env.saved
  have key := readAfterItem call effects (env.key.2.1.mono h.subset) (below h.key) h.env.value.2.2
  have cleanup : Cleanup p remaining base sp guard canary r t.mem :=
    ⟨⟨mapped env.code.1 env.code.2.1 (env.code.2.2.mono h.subset), env.code.2⟩,
      ⟨mapped env.release.1 env.release.2.1 (env.release.2.2.mono h.subset), env.release.2⟩,
      env.frame, env.aligned, env.caller, saved, env.key.1, env.key.2.1, key.trans env.key.2.2⟩
  obtain ⟨image, ex, reserve⟩ := truthPrefix h.tests.code h.keep.verifier
  have ready : CheckedArrives p t (fun u =>
      u.pc = base + 380 ∧ Ready r sp guard 0 u.regs ∧ u.mem = t.mem) := by
    have text := mapped image ex reserve
    obtain ⟨_, link, _, _, _, _, _, _, _, _, args⟩ := call
    obtain ⟨pc, regs, heap⟩ := t
    dsimp only at ret restore no copy text
    rw [link] at ret
    subst pc
    obtain ⟨_, top, gp, tp, s0, s1, _, s3, s4, _, _, s7, s8, _⟩ := restore
    have current : Live r sp guard regs := by
      simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
    exact failedItem text h.tests.frame.1 h.tests.align current no copy ex
  obtain ⟨start, path, dest, state, same⟩ := ready
  have item := view.restrict h.subset
  rw [← same] at item cleanup
  obtain ⟨back, freed, last, out, trace, link, step, pc, restored, result, kept⟩ :=
    finishStack cleanup dest state.1 state.2.1 state.2.2 item.header item.nonempty item.fits
      item.slots item.owned item.entries (runtime start path dest)
  rw [same] at kept
  refine ⟨start, back, path, dest, freed, last, out, trace, link, step, pc, restored, result,
    ?_, ?_⟩
  · intro nz
    obtain ⟨_, _, _, _, _, _, _, _, err, _⟩ := call
    rw [err] at status
    rw [kept.read (h.status nz)]
    exact status nz
  intro a k safe
  have prior := readAfterItem call effects (safe.1.mono h.subset) (below safe.2.1) safe.2.2
  exact (kept.read safe.1).trans (prior.trans (before _ _ safe.2.2))

end BtcLean.Impl.ISA.RV64.Verify
