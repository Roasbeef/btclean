import BtcLean.Impl.ISA.RV64.VerifyBranches
import BtcLean.Impl.ISA.RV64.VerifyTruth

/-!
  # From a true RV64 stack item to the final branch

  The verifier clears its temporary program before checking either
  template. Both the vector headers and the saved P2SH bit survive
  this initialization. The subsequent calls cannot disturb the headers.

  Checked claims:
  * After the clear the program has no backing buffer.
  * The short-template routes preserve the main and copied stacks.
  * Witness enforcement and witness emptiness select the final branch.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r regs : Nat → Word} {s t : State}
  {base sp low guard witness : Word} {enabled empty p2sh ok : Bool}

/-- The instructions cannot write to any executable byte. -/
theorem TemplateText.executed {image : Array (BitVec 8)}
    (text : TemplateText p s.mem low base image) (path : CheckedTrace p s t) :
    TemplateText p t.mem low base image :=
  ⟨path.mapped text.1 text.2.1.2, text.2⟩

/-- The size field, relocated guard pointer and witness cursors are
outside the local writes that initialize the temporary program. -/
def ClearSafe (base sp witness : Word) (r : Nat → Word) (enabled : Bool) : Prop :=
  DisjointRead sp 128 base verdictCode.size ∧ DisjointRead sp 128 (r 11 + 28) 4 ∧
    DisjointRead sp 128 (base + 0x6b6b06) 8 ∧ (enabled → DisjointRead sp 128 witness 16)

/-- The three checked stores preserve the inputs to both template checks. -/
theorem TemplateEnv.cleared (env : TemplateEnv p s.mem base sp low guard witness r enabled empty)
    (safe : ClearSafe base sp witness r enabled)
    (path : CheckedTrace p s t) (frame : Framed s.mem t.mem sp 128) :
    TemplateEnv p t.mem base sp low guard witness r enabled empty := by
  refine ⟨env.code.executed path, env.p2sh.executed path, env.program.executed path,
    env.top, env.aligned, env.frame, env.localStack,
    ⟨env.cell.1, env.cell.2.1, (frame _ _ safe.2.2.1).trans env.cell.2.2⟩,
    env.key, ⟨env.length.1, env.length.2.1, ?_⟩, ?_⟩
  · exact env.length.2.2.after (frame _ _ safe.2.1) (fun _ _ h => h)
      (fun _ _ h i k fit => frame _ _ (h.2.1.field i k fit))
  · intro on
    obtain ⟨away, view⟩ := env.vector on
    exact ⟨away, view.after frame (safe.2.2.2 on)⟩

/-- The shared helper region ends before the first stack header. -/
theorem beyondSlots {off : Word} {n : Nat} (top : sp = low + 96)
    (lo : 24 ≤ off.toNat) (hi : off.toNat + n ≤ 720) :
    DisjointRead low 120 (sp + off) n := by
  intro i bound
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 120 ≤ (96 + (off.toNat + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
  omega

/-- Both stack headers and the saved registers survive the template
calls. All other reads outside the two local regions also survive. -/
def Routed (sp low : Word) (m heap : Memory) : Prop :=
  Keeps sp 56 104 m heap ∧ Keeps sp 600 720 m heap ∧
  (∀ a n, DisjointRead sp 128 a n → DisjointRead low 120 a n → readLE heap a n = readLE m a n) ∧
  readLE heap (sp + 104) 8 = 0

private theorem routeFrame {out : Memory} (top : sp = low + 96)
    (clear : Framed m heap sp 128) (kept : Keeps sp 8 104 m heap)
    (null : readLE heap (sp + 104) 8 = 0) (calls : Framed heap out low 120) :
    Routed sp low m out := by
  refine ⟨?_, ?_, fun a n first second => (calls _ _ second).trans (clear _ _ first),
    (calls _ _ (beyondSlots top (by decide) (by decide))).trans null⟩
  · intro off lo hi
    exact (calls _ _ (beyondSlots top (by omega) (by omega))).trans (kept off (by omega) hi)
  · intro off lo hi
    exact (calls _ _ (beyondSlots top (by omega) hi)).trans (keeps_upper clear off (by omega) hi)

/-- From a true stack test with a short locking script the verifier
reaches success exactly when no unexpected witness is present. -/
theorem routeShort (env : TemplateEnv p s.mem base sp low guard witness r enabled empty)
    (safe : ClearSafe base sp witness r enabled)
    (truth : TopChoice base sp guard r regs m true s) (ptr : regs 18 = witness)
    (flag : r 13 &&& 2048 = if enabled then 2048 else 0)
    (bit : readLE s.mem (sp + 8) 8 = if p2sh then 1 else 0)
    (flags : enabled → p2sh) (off : r 13 &&& 256 = 0) :
    CheckedArrives p s (fun t =>
      Routed sp low m t.mem ∧ Decision base sp guard r t.mem (!(enabled && !empty)) t) := by
  obtain ⟨addr, rs, before⟩ := s
  obtain ⟨dest, same, args, yes, witnessPtr, _⟩ := truth
  dsimp only at dest same args yes witnessPtr env bit
  subst addr before
  obtain ⟨u, clear, pc, saved, frame, kept, null⟩ := clearProgram env.code.1 safe.1
    env.frame.2 env.align args yes (witnessPtr.trans ptr) flag env.code.2.1
  have next := TemplateEnv.cleared env safe clear frame
  have p2shBit := (kept 8 (by decide) (by decide)).trans bit
  obtain ⟨t, tests, final, calls, decision⟩ := chooseShort next pc saved p2shBit flags off
  have eq := decision.2.1
  subst final
  exact ⟨t, clear.trans tests, routeFrame env.top frame kept null calls, decision⟩

end BtcLean.Impl.ISA.RV64.Verify
