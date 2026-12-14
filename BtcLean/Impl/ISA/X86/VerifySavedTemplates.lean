import BtcLean.Impl.ISA.X86.VerifySavedTest

/-!
  # Template checks for the empty x86-64 locking script

  The verifier reloads the original input stack cursors and inspects
  the selected witness only if the corresponding flag is set. Both
  template functions still have their bytes at the common load bias.

  Checked claims:
  * The empty script misses both the P2SH and witness templates.
  * A nonempty witness selects the unexpected witness path exactly
    when witness checking is enabled.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {bias base sp low fs canary buf src dst ptr : Word} {n : Nat}
  {live remaining : Word → Prop} {response : State → Option State} {s t u w x : State}
  {flags : Script.Flags} {items : List (List UInt8)}

/-- The returned stack supplies the main vector bounds. The saved
P2SH bit is one and the original flags and selected witness determine
whether the verifier must inspect witness cursors. -/
theorem Suffix.savedInputs (h : Suffix p live remaining m bias sp low fs r flags items)
    (back : SavedBack live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n w) :
    TemplateInputs p w.mem sp (r 6) (selected bias r) src (src + 24) true flags.witness
      items.isEmpty := by
  obtain ⟨_, _, _, _, _, _, _, inputs, witnessEq, bit, ⟨header, _⟩, keep⟩ := back
  have last := header.2.1
  rw [BitVec.add_assoc] at last
  refine ⟨inputs.2.1, bit, ?_, ?_, header.1, last, witnessEq, ?_, fun yes =>
    (h.vector yes).1.2.2.1⟩
  · rw [inputs.2.2.2.1, h.flag]
  · rw [inputs.2.2.2.1, h.off]
  · intro yes
    exact (h.vector yes).2.after fun i hi => keep _ _ ((h.vector yes).1.field i 8 hi)

/-- The checked prefix preserves the two helper symbols and the
empty script's size field in either prevector layout. -/
theorem Suffix.savedTests (h : Suffix p live remaining m bias sp low fs r flags items)
    (ctx : Context p m bias sp fs (r 9) canary)
    (pk : EmptyScript p m sp (r 9) (r 6)) (safe : DisjointRead sp 2632 (r 6) 32)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t)
    (copy : Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u)
    (setup : CheckedTrace p u w)
    (back : SavedBack live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n w) :
    TemplateEnv p w.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, keep⟩ := back
  have shapes := shapeLocations bias
  dsimp only at shapes
  have p2sh := h.p2sh
  have program := h.program
  rw [← shapes.1] at p2sh
  rw [← shapes.2] at program
  have current {a : Word} {code : Array (BitVec 8)}
      (image : TemplateText p m sp a code) (span : Span live a code.size) :
      TemplateText p w.mem sp a code :=
    ⟨savedImage path run copy setup image.1 image.2.1 image.2.2 span, image.2⟩
  refine ⟨current h.text (h.image.mono h.subset), current p2sh.1 p2sh.2,
    current program.1 program.2, ctx.read, ctx.write, ctx.aligned, ctx.tls, ctx.away.1,
    pk.1.1, safe, ?_⟩
  have size := keep (r 6 + 28) 4
    ⟨h.script.1.field 28 4 (by decide), h.script.2.field 28 4 (by decide), pk.2⟩
  rcases pk.1.2.2 with inline | ⟨external, _⟩
  · exact ⟨r 6, 0, .inl ⟨size.trans inline, by decide, rfl⟩, by decide⟩
  · exact ⟨readLE w.mem (r 6) 8, 0, .inr ⟨size.trans external, rfl⟩, by decide⟩

/-- An empty locking script with the saved positive stack selects
success unless witness checking finds a nonempty witness. -/
theorem chooseSavedNumber (env : TemplateEnv p m base sp fs (r 6))
    (inputs : TemplateInputs p m sp (r 6) ptr src (src + 24) true flags.witness items.isEmpty)
    (choice : TopChoice base sp fs (r 9) src (src + 24) m true x) :
    CheckedArrives p x (Chosen base sp fs (r 9) src (src + 24)
      (cleared m sp flags.witness) (!flags.witness || items.isEmpty)) := by
  obtain ⟨pc, regs, fl, mem, tls⟩ := x
  obtain ⟨loc, same, thread, args, _, _, yes⟩ := choice
  dsimp only at loc same thread args yes
  subst pc mem tls
  exact chooseShort env inputs ⟨args, yes⟩ (fun _ => rfl)

end BtcLean.Impl.ISA.X86.Verify
