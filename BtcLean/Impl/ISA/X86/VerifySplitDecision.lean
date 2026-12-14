import BtcLean.Impl.ISA.X86.VerifyStackBranches

/-!
  # Disabled template branches on the x86-64 verifier

  The verifier reloads its flags even when neither template is
  enabled. In that case the linked code selects success for a true top
  without a call to either script predicate.

  Checked claims:
  * Clear P2SH, WITNESS and CLEANSTACK bits reach success after
    a true top.
  * Both Boolean cases release all occupied stack items and the
    entire allocation before returning.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

open StackItems (Items)

variable {items : Items} {ret array err last pk witnessPtr : Word} {capacity : Nat} {empty : Bool}

private theorem choosePlain (text : TemplateText p m sp base verdictCode)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (aligned : sp.toNat % 16 = 0)
    (h : TemplateInputs p m sp pk witnessPtr array last false false empty)
    (args : TemplateArgs sp err r) :
    CheckedArrives p ⟨base + 950, r, f, m, fs⟩
      (Decision base sp fs err array last (cleared m sp false) true) := by
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, start, dest, thread, live, same, flags⟩ :=
    clearProgram (f := f) (fs := fs) text.1 text.2.2 read write aligned args rfl h.mask text.2.1
  dsimp only at dest thread live same flags
  subst seg mem
  have now := text.after (cleared_frame m sp false)
  have inputs := h.cleared
  rw [ite_eq_right (by decide)] at dest
  subst pc
  obtain ⟨_, ⟨pc, regs, g, heap, seg⟩, next, dest, tls, same, keep, bits⟩ :=
    selectP2SH (fs := fs) (f := fl) now.1 read live inputs.slot now.2.1
  dsimp only at dest tls same keep bits
  rw [ite_eq_right (by decide)] at dest
  subst seg heap pc
  have clean : (regs 0).truncate 32 &&& 256 = 0 := by rw [bits, flags, h.clean]
  obtain ⟨_, t, path, result⟩ :=
    plain (fs := fs) (f := g) now.1 read keep clean inputs.start inputs.stop now.2.1
  exact ⟨valid, t, start.trans (next.trans path), result⟩

/-- With both template checks disabled the Boolean top determines
the returned status and result. Both branches release the stack. -/
theorem finishPlainChoice {truth : Bool}
    (text : TemplateText p m sp base verdictCode) (aligned : sp.toNat % 16 = 0)
    (inputs : TemplateInputs p m sp (r 6) witnessPtr array (stackEnd array items)
      false false empty)
    (choice : TopChoice base sp fs (r 9) array (stackEnd array items) m truth s)
    (cleanup : Cleanup p remaining base sp fs canary ret r m)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span remaining (r 9) 4)
    (frame : Span live sp 2640) (sub : ∀ a, remaining a → live a)
    (stack : MainStack p live m sp array capacity items) (copy : Backup m sp)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      StackReleases p remaining response base sp array capacity items start) :
    ThroughStack p remaining response base sp array capacity items s
      (Decided r remaining m sp fs ret (pushStatus truth truth) truth) := by
  obtain ⟨pc, regs, flags, mem, tls⟩ := s
  obtain ⟨loc, same, thread, args, stop, beginPtr, yes⟩ := choice
  dsimp only at loc same thread args stop beginPtr yes
  subst pc mem tls
  cases truth
  · obtain ⟨_, u, path, entry, tls, leave, route⟩ :=
      routeFalse (f := flags) (fs := fs) cleanup.code.1 cleanup.access cleanup.write slot copy
        args beginPtr stop cleanup.code.2.1
    exact returnStackDecision cleanup slot keep frame sub stack path entry tls leave route
      (runtime u path entry)
  obtain ⟨_, mid, checks, chosen⟩ :=
    choosePlain (f := flags) text cleanup.access cleanup.write aligned inputs ⟨args, yes⟩
  have temp : TemplateFrame (cleared m sp false) (cleared m sp false) sp := fun _ _ _ => rfl
  have now := text.after (cleared_frame m sp false)
  obtain ⟨_, start, final, entry, tls, leave, ready⟩ :=
    publish now.1 cleanup.access cleanup.write slot (copy.after temp) chosen now.2.1
  have path := checks.trans final
  refine returnStackDecision cleanup slot keep frame sub stack path entry tls leave ?_
    (runtime start path entry)
  rw [ready]
  exact temp.routed _ _

end BtcLean.Impl.ISA.X86.Verify
