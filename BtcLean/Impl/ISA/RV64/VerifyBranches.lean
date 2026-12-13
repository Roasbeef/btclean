import BtcLean.Impl.ISA.RV64.VerifyTemplateCalls

/-!
  # The three legacy continuations for short RV64 locking scripts

  Witness enforcement requires P2SH. Under that constraint three
  branches remain. They execute zero, one or two template calls.
  After the calls, only witness enforcement and witness emptiness
  determine the final decision.

  Checked claims:
  * A disabled witness flag skips the witness check and vector loads.
  * An active flag invokes both linked templates.
  * Each branch preserves all data outside the shared 120-byte area.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r regs : Nat → Word} {s t : State}
  {base sp low guard witness : Word} {enabled empty p2sh ok : Bool}

/-- The chosen branch has a known status destination, with any memory
changes confined to the three operand slots and the helper frames. -/
def Chosen (base sp low guard : Word) (r : Nat → Word) (m : Memory)
    (ok : Bool) (t : State) : Prop :=
  ∃ heap, Framed m heap low 120 ∧ Decision base sp guard r heap ok t

private theorem prepend (first : CheckedTrace p s t) (write : Framed m heap low 120)
    (rest : CheckedArrives p t (Chosen base sp low guard r heap ok)) :
    CheckedArrives p s (Chosen base sp low guard r m ok) := by
  obtain ⟨u, path, final, second, choice⟩ := rest
  exact ⟨u, first.trans path, final, joinFrames write second, choice⟩

/-- From the common call site the P2SH test returns false. The
witness rule alone determines whether the legacy result stands. -/
theorem chooseP2SH (env : TemplateEnv p m base sp low guard witness r enabled empty)
    (args : TemplateArgs r sp guard witness enabled regs)
    (zero : readLE m (sp + 16) 8 = 0) (off : r 13 &&& 256 = 0) :
    CheckedArrives p ⟨base + 878, regs, m⟩
      (Chosen base sp low guard r m (!(enabled && !empty))) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, no, saved, frame, bit⟩ := callP2SH env args zero
  dsimp only at dest no saved frame bit
  subst pc
  have next := env.after frame
  obtain ⟨yes, flags, ptr, _, check⟩ := saved
  obtain ⟨u, rest, decision⟩ :=
    afterP2SH next.code.1 next.frame.1 next.align yes no (by rw [flags, off])
      check ptr bit (fun on => (next.vector on).2) next.code.2.1
  exact ⟨u, path.trans rest, heap, frame, decision⟩

/-- Witness enforcement and P2SH both enabled cause two negative
template calls. Only an empty witness vector permits acceptance. -/
theorem chooseWitness (env : TemplateEnv p m base sp low guard witness r true empty)
    (args : TemplateArgs r sp guard witness true regs)
    (bit : readLE m (sp + 8) 8 = 1) (off : r 13 &&& 256 = 0) :
    CheckedArrives p ⟨base + 1048, regs, m⟩ (Chosen base sp low guard r m empty) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, no, saved, frame, flag⟩ := callWitness env args bit
  dsimp only at dest no saved frame flag
  subst pc
  have next := env.after frame
  obtain ⟨⟨addr, out, mem⟩, rest, loc, live, change, zero⟩ :=
    missedWitness next.code.1 next.safe next.frame.1 next.frame.2 next.align saved no
      flag next.code.2.1
  dsimp only at loc live change zero
  subst addr
  have writes := joinFrames frame (localFrame env.top change)
  have final := chooseP2SH (env.after writes) live zero off
  simp only [Bool.true_and, Bool.not_not] at final
  exact prepend (path.trans rest) writes final

/-- With witness enforcement disabled, either P2SH setting accepts
the true legacy stack. Only the enabled P2SH branch calls a helper. -/
theorem chooseLegacy (env : TemplateEnv p m base sp low guard witness r false empty)
    (args : TemplateArgs r sp guard witness false regs)
    (bit : readLE m (sp + 8) 8 = if p2sh then 1 else 0) (off : r 13 &&& 256 = 0) :
    CheckedArrives p ⟨base + 666, regs, m⟩ (Chosen base sp low guard r m true) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, same, saved⟩ :=
    selectP2SH env.code.1 env.frame.1 env.align args bit env.code.2.1
  dsimp only at dest same saved
  subst pc heap
  cases p2sh
  · obtain ⟨t, rest, decision⟩ :=
      plain env.code.1 saved.1 (by rw [saved.2.1, off]) env.code.2.1
    exact ⟨t, path.trans rest, m, fun _ _ _ => rfl, decision⟩
  obtain ⟨⟨addr, out, mem⟩, rest, loc, live, change, zero⟩ :=
    noWitness env.code.1 env.frame.2 env.align saved env.code.2.1
  dsimp only at loc live change zero
  subst addr
  have writes := localFrame env.top change
  exact prepend (path.trans rest) writes (chooseP2SH (env.after writes) live zero off)

/-- Both flag values after program initialization reach the same
decision as the independent legacy rule, with witness implying P2SH. -/
theorem chooseShort (env : TemplateEnv p s.mem base sp low guard witness r enabled empty)
    (pc : s.pc = if enabled then base + 1048 else base + 666)
    (args : TemplateArgs r sp guard witness enabled s.regs)
    (bit : readLE s.mem (sp + 8) 8 = if p2sh then 1 else 0)
    (flags : enabled → p2sh) (off : r 13 &&& 256 = 0) :
    CheckedArrives p s (Chosen base sp low guard r s.mem (!(enabled && !empty))) := by
  obtain ⟨addr, rs, heap⟩ := s
  dsimp only at pc args bit env
  subst addr
  cases enabled
  · exact chooseLegacy env args bit off
  rw [flags rfl] at bit
  simp only [Bool.true_and, Bool.not_not]
  exact chooseWitness env args bit off

end BtcLean.Impl.ISA.RV64.Verify
