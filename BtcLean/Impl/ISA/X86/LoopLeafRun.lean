import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.X86.LoopLeafSpend
import BtcLean.Impl.ISA.X86.LoopOver

/-!
  # Execute for a spend by a tapscript on x86-64

  The input script is empty, so the engine starts at the output script. It puts the output
  key on the stack. Then Step calls verifyWitnessProgram, and the loop runs the tapscript.

  Checked claims:
  * `leaf_runs`: from any place in the output script the loop returns nil if and only if the
    rule accepts.
  * `execute_leaf`: Execute returns nil if and only if `verifyScript` accepts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {link prog wit : Word} {S : Scripts} {s : State}
  {d k f less low e_ fee pay most more i room : Nat} {items : List Item}
  {key control script : List UInt8} {inputs : List (List UInt8)} {spend : SpendContext}
  {need one : Nat} {m : Memory}

/-- The rule after the run of the output script. -/
def LeafLeft (ctx : Script.Context) (spend : SpendContext) (witness inputs : List (List UInt8))
    (script : List UInt8) : Except Script.ScriptError (List (List UInt8)) → Prop
  | .ok stack => TapRule ctx spend witness inputs script stack
  | .error _ => False

/-- A lower bound for each opcode needs less heap. -/
theorem cheaper (h : Ready (j.under need) w m) (cheap : one ≤ j.fee) :
    Ready ((j.pay one).under need) w m :=
  { h with
    enough := by
      have rich : (j.ctx.script.length - w.pos) * j.fee + j.hoard w.st.validationWeight w.room +
        w.spare ≤ j.H.room m := h.enough
      have less := Nat.mul_le_mul_left (j.ctx.script.length - w.pos) cheap
      change (j.ctx.script.length - w.pos) * one + j.hoard w.st.validationWeight w.room +
        w.spare ≤ j.H.room m
      omega }

/-- The loop runs the output script and then the tapscript. One opcode of the tapscript takes at
most `one` bytes of the heap. -/
theorem leaf_runs (K : StepNeeds j lib k) (N : EndNeeds j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (cheap : one ≤ j.fee) (L : LeafNeeds (j.pay one) lib f less low e_ fee pay most more)
    (steps : ∀ obj new text size, new.toNat % 8 = 0 → StepNeeds (leafJob (j.pay one) obj spend
      (items.map Item.bytes).reverse most new text size script) lib k)
    (T : LeafSpend (j.pay one) lib w spend i prog wit key control script inputs items room fee most
      more f s.mem)
    (h : Round j w link s) (inside : w.pos < j.ctx.script.length) (top : 64 ≤ w.a.top)
    (second : j.pl.index = 1 ∧ j.pl.count = 2)
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (canonical : link.toNat < 2 ^ 47) (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need) :
    Served j.p lib (Over j w link [(j.pl.vm + 288, 24)] (LeafLeft j.ctx spend
      (items.map Item.bytes).reverse inputs script
      ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  have rich := T.rich
  unfold leafBudget at rich
  have pays : 4 * j.H.charge 24 ≤ w.spare :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans rich
  refine (runs_out K N.toTurnCode top (by omega) canonical inside h.approach).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact id))
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  have T1 := T.went (cheaper ready cheap) { went with }
  obtain ⟨sameA, sameG, _⟩ := went.same
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  refine (leaf_exits (j := j.pay one) { N with } C L steps T1.tree T1.base T1.early T1.crowd
    T1.parsed T1.weight T1.space (cheaper ready1 cheap) top pos1 closed second mark canonical deep
    T1.rich run1 self keeps hold).mono fun u L =>
      ((⟨L.run, L.verdict, L.spent⟩ : Over j w1 link _ _ t.mem u).congr ?_).back went
  rw [result]
  exact Iff.rfl

/-- Execute runs the output script and the tapscript and returns the verdict of
`verifyScript`. -/
theorem execute_leaf (two : j.pl.count = 2) (K : StepNeeds (j.script S 1) lib k)
    (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (cheap : one ≤ j.fee)
    (L : LeafNeeds ((j.script S 1).pay one) lib f less low e_ fee pay most more)
    (steps : ∀ obj new text size, new.toNat % 8 = 0 →
      StepNeeds (leafJob ((j.script S 1).pay one) obj spend (items.map Item.bytes).reverse most new
        text size script) lib k)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (rules : j.ctx.sigVersion = .base ∧ j.ctx.flags.witness = true ∧ j.ctx.flags.taproot = true)
    (empty : (S 0).1 = []) (found : (S 1).1 = versionOneScript key)
    (T : LeafSpend ((j.script S 1).pay one) lib w spend i prog wit key control script inputs items
      room fee most more f s.mem)
    (thin : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need) (h : Called (j.script S 1) w link s) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s)
      s := by
  have output : (S 1).1 = 0x51 :: 0x20 :: key := by
    rw [found, versionOneScript, Script.pushEncoding]
    simp [T.tree.size]
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, output]
    exact Nat.succ_pos _
  refine (execute_over (j := j.script S 1) (N.script 1).toTurnCode own N.version top h
    (spared_header (j := j.script S 1) thin)
    fun u round away => (leaf_runs (j := j.script S 1) K (N.script 1).toEndNeeds C cheap L steps
      (LeafSpend.off (j := (j.script S 1).pay one) T two (cheaper h.ready cheap) away) round inside
      top ⟨rfl, two⟩ mark (by decide) deep).mono fun t L =>
        L.congr ?_).mono fun t done => ⟨done.run, done.verdict, done.spent⟩
  rw [empty, fresh.1, fresh.2]
  obtain ⟨⟨flags, version, checker, old⟩, base⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [base] at rules
  obtain ⟨rfl, segwit, taproot⟩ : version = .base ∧ _ := rules
  obtain ⟨st, ran, tail, eq⟩ := run_outputKey (flags := flags) T.tree.size checker
  change LeafLeft { j.ctx with script := (S 1).1 } spend _ inputs script
    ((run { j.ctx with script := (S 1).1 } (S 1).1 (.initial [] 0)).map (·.stack)) ↔ _
  rw [output, base]
  dsimp only
  rw [ran]
  change TapRule _ spend _ inputs script st.stack ↔ _
  rw [eq]
  exact (tapscript_rule (ctx := ⟨flags, .base, checker, 0x51 :: 0x20 :: key⟩) T.tree.split T.early
    T.tree.size segwit taproot).symm

end BtcLean.Impl.ISA.X86.Loop
