import BtcLean.Impl.ISA.Spend.ScriptPathRule
import BtcLean.Impl.ISA.X86.TreePathFields
import BtcLean.Impl.ISA.X86.TreePathLeaf

/-!
  # The commitment part of a Taproot script path on btcd x86-64

  This module joins the calls of verifyWitnessProgram up to the leaf version:
  the parser of the control block and the check of the commitment.

  Checked claims:
  * If the control block and the script commit to the witness program by the rule
    of Script, then every run reaches the test of the leaf version, and the
    frame holds the script and the leaf version.
  * If they do not, then every run returns an error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow lastRow_span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (commitCost commits_iff commits_parses)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (TreeTools blockRun commitRun)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)
open BtcLean.Script.Taproot (verifyScriptPath ControlBlock)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm wit cap link : Word}
  {depth e fee most k : Nat} {I : Word → Prop} {s : State} {post : State → Prop}
  {program control script : List UInt8}

/-- The heap that the two calls take at most. The parser rejects a control block with more than
128 nodes. -/
def checkCost (H : GoHeap) (fee : Nat) (control : List UInt8) : Nat :=
  fee + H.charge 24 + commitCost H fee (min 128 ((control.length - 33) / 32))

/-- An error of the parser is cheaper. -/
theorem le_checkCost : fee + H.charge 24 ≤ checkCost H fee control := Nat.le_add_right _ _

/-- The words that the rest of the function needs are in the frame. -/
theorem leafed_sub {data len room x : Word} {r : Nat → Word} :
    ∀ q ∈ leafed data len room k (entered link vm wit cap),
      q ∈ leafed data len room k (parts r x (counted link vm wit cap k)) := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (.tail _ (.head _))
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  iterate 22 refine .tail _ ?_
  exact mem

/-- The function has returned to its caller. -/
def Stopped (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (t : State) : Prop :=
  Runs link (sp + 392) g t ∧
    GoLocals writerAssert p H ⟨sp, depth, 424⟩ g I start start verifyArea [] cost t.mem

/-- The function checks the commitment. -/
theorem commitRuns (code : Linked p I s.mem (verify, btcdAMD64VerifyWitnessProgram))
    (tools : TreeTools p lib H I s.mem e fee most)
    (h : InVerify p H sp g depth I s.mem s.mem (Runs (verify + 2757) sp g)
      (entered link vm wit cap) 0 s)
    (args : s.regs 1 = word k ∧ s.regs 13 = wit) (many : 2 ≤ k ∧ k < 2 ^ 60)
    (canonical : link.toNat < 2 ^ 47) (deep : 8 ≤ e ∧ e + 552 ≤ depth)
    (engine : Span (fun x => p.readable x ∧ I x) vm 440)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * k))
    (held : SliceAt (fun x => p.readable x ∧ I x) s.mem (vm + 392) program)
    (first_ : SliceAt (fun x => p.readable x ∧ I x) s.mem (lastRow wit k) control)
    (second : SliceAt (fun x => p.readable x ∧ I x) s.mem (lastRow wit (k - 1)) script)
    (limit : (readLE s.mem (lastRow wit k + 16) 8).toNat < 2 ^ 63) (wide : program.length = 32)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : checkCost H fee control ≤ H.room s.mem)
    (refused : ∀ t, verifyScriptPath program control script ≠ true → t.regs 0 ≠ 0 →
      Stopped p H sp g link depth I s.mem (checkCost H fee control) t → Served p lib post t)
    (agreed : ∀ t, verifyScriptPath program control script = true → t.regs 0 = 0 →
      InVerify p H sp g depth I s.mem s.mem (Runs (verify + 3082) sp g)
        (leafed (readLE s.mem (lastRow wit (k - 1)) 8) (word script.length)
          (readLE s.mem (lastRow wit (k - 1) + 16) 8) k (entered link vm wit cap))
        (checkCost H fee control) t →
      UInt8.ofBitVec (t.mem (sp + 265)) = control.headD 0 &&& 0xfe → Served p lib post t) :
    Served p lib post s := by
  have user := tools.base.user
  have row1 := lastRow_span rows (by omega : 0 < k)
  have row2 : Span (fun x => p.readable x ∧ I x) (lastRow wit (k - 1)) 24 :=
    rows.field (24 * (k - 1 - 1)) 24 (by omega)
  refine .block (parseCall user code h args many row1 (by omega)) fun t ⟨ht, t0, t3, t1⟩ => ?_
  have inner := ht.locals.frame
  refine (blockRun (D := depth) (bytes := control) (tools.now inner) ht.run
    (inner.enter (d := depth) (top := 40) (Nat.le_refl _) (by dsimp only; decide)).rebase
    ht.locals.cached (by omega)
    (by
      rw [t0, t3, first_.size]
      exact first_.arg inner (Nat.le_refl _) (by dsimp only; decide) t1)
    (by rw [t1]; exact limit) (by omega) (by
      have := ht.locals.effect.grown.room
      have := le_checkCost (H := H) (fee := fee) (control := control)
      omega)).bind fun u ⟨back, verdict, regs, effect⟩ => ?_
  have hu := ht.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
  refine Served.block (storeParts user code hu) fun v ⟨hv, v2, v11⟩ => ?_
  refine Served.block (copyParts (r := u.regs) user code hv) fun x ⟨w, hx, x0, x2, x11⟩ => ?_
  replace x2 := x2.trans v2
  have link_ : ((384, 8, link) : Nat × Nat × Word) ∈
      parts u.regs w (counted link vm wit cap k) := by simp
  by_cases bad : readLE u.mem sp 8 = 0
  swap
  · rw [ite_eq_right (by rwa [v2])] at hx
    refine Served.block (parseRefused user code hx link_ canonical)
      fun y ⟨⟨run, ym⟩, y0, _⟩ => ?_
    refine refused y (fun ok => bad (verdict.mpr (commits_parses ok))) (by rwa [y0, x2]) ⟨run, ?_⟩
    rw [ym]
    exact (hx.locals.forget (List.forall_mem_nil _)).weaken (by
      have := le_checkCost (H := H) (fee := fee) (control := control)
      omega)
  rw [ite_eq_left (by rw [v2, bad])] at hx
  obtain ⟨cb, parsed, -⟩ := verdict.mp bad
  obtain ⟨n, small, size⟩ := (ControlBlock.parse_isSome_iff control).mp (by rw [parsed]; rfl)
  replace small : n ≤ 128 := small
  replace regs := regs bad
  rw [t0, t1, ht.locals.frame.read (b := readLE s.mem (lastRow wit k) 8) (n := 1) (by
    have one := first_.span.field 0 1 (by omega)
    rw [show readLE s.mem (lastRow wit k) 8 + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at one
    exact one.mono fun _ h => h.2)] at regs
  have nodes : min 128 ((control.length - 33) / 32) = n := by omega
  have cost_ : checkCost H fee control = fee + H.charge 24 + commitCost H fee n := by
    rw [checkCost, nodes]
  rw [cost_] at room refused agreed
  refine Served.block (commitCall user code hx many engine row2 (by omega))
    fun y ⟨hy, y0, y3, y1, y7, y6, y8, y9⟩ => ?_
  replace y0 := y0.trans x0
  have inner := hy.locals.frame
  have c1 : vm + 400 = vm + 392 + 8 := by rw [BitVec.add_assoc]; rfl
  have c2 : vm + 408 = vm + 392 + 16 := by rw [BitVec.add_assoc]; rfl
  rw [c1, held.size] at y1
  rw [c2] at y7
  rw [second.size] at y8
  have sub : ∀ q ∈ parts u.regs w (counted link vm wit cap k),
      q ∈ leafed (readLE s.mem (lastRow wit (k - 1)) 8) (readLE s.mem (lastRow wit (k - 1) + 8) 8)
        (readLE s.mem (lastRow wit (k - 1) + 16) 8) k
        (parts u.regs w (counted link vm wit cap k)) :=
    fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem)))
  refine (commitRun (D := depth) (n := n) (key := (control.drop 1).take 32)
    (proof := control.drop 33) (program := program) (script := script)
    (parity := control.headD 0 &&& 1 == 1) (v := control.headD 0 &&& 0xfe) (tools.now inner)
    hy.run (inner.enter (d := depth) (top := 56) (Nat.le_refl _) (by dsimp only; decide)).rebase
    hy.locals.cached (by omega)
    (by
      rw [y0]
      exact parsedFields hy sub (Nat.le_refl _) first_ size limit regs)
    (by
      rw [y3, y1, y7]
      exact held.arg inner (Nat.le_refl _) (by dsimp only; decide) rfl)
    (by
      rw [y6, y8, y9]
      exact second.arg inner (Nat.le_refl _) (by dsimp only; decide) rfl)
    (by rw [List.length_take, List.length_drop]; omega) (by rw [List.length_drop]; omega) (by omega)
    (by omega) short (by have := hy.locals.effect.grown.room; omega)).bind
    fun z ⟨back, verdict, effect⟩ => ?_
  have hz := hy.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [← commits_iff size small wide] at verdict
  by_cases ok : z.regs 0 = 0
  · have version : UInt8.ofBitVec (z.mem (sp + 265)) = control.headD 0 &&& 0xfe := by
      have fields := parsedFields (e := depth) hz sub (Nat.le_refl _) first_ size limit regs
      have leaf := fields.leaf
      rwa [BitVec.add_assoc] at leaf
    refine agreed z (verdict.mp ok) ok ?_ version
    rw [second.size] at hz
    exact (hz.forget leafed_sub).weaken (by omega)
  refine Served.block (commitRefused user code hz ok (sub _ link_) canonical)
    fun y ⟨⟨run, ym⟩, y0, _⟩ => ?_
  refine refused y (fun yes => ok (verdict.mpr yes)) (by rwa [y0]) ⟨run, ?_⟩
  rw [ym]
  exact (hz.locals.forget (List.forall_mem_nil _)).weaken (by omega)

end BtcLean.Impl.ISA.X86.WitnessTree
