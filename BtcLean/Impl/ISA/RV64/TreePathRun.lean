import BtcLean.Impl.ISA.RV64.BlockParseRun
import BtcLean.Impl.ISA.RV64.TreePathFields
import BtcLean.Impl.ISA.RV64.TreePathLeaf
import BtcLean.Impl.ISA.Spend.ScriptPathRule

/-!
  # The commitment part of a Taproot script path on btcd RV64

  This module joins the calls of verifyWitnessProgram up to the leaf version:
  the parser of the control block and the check of the commitment.

  Checked claims:
  * If the control block and the script commit to the witness program by the rule
    of Script, then every run reaches the test of the leaf version, and the
    frame holds the script and the leaf version.
  * If they do not, then every run returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn TreeTools blockRun commitRun block commit)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (verifyScriptPath ControlBlock)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm wit cap link : Word}
  {depth e fee most k : Nat} {I : Word → Prop} {s : State} {post : State → Prop}
  {program control script : List UInt8}

/-- The heap that the two calls take at most. -/
def checkCost (H : GoHeap) (fee : Nat) (control : List UInt8) : Nat :=
  fee + H.charge 24 + commitCost H fee ((control.length - 33) / 32)

/-- The heap is monotone in the number of nodes, so an error is cheaper. -/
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
  t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = g ∧
    GoLocals writerAssert p H ⟨sp, depth, 424⟩ g I start start verifyArea [] cost t.mem

/-- The function checks the commitment. -/
theorem commitRuns (code : Linked p I s.mem (verify, btcdRV64VerifyWitnessProgram))
    (tools : TreeTools p lib H I s.mem e fee most) (vector : Constant p I s.mem (vectorFlag, #[0]))
    (h : InVerify p H sp g depth I s.mem s.mem (verify + 2096) (entered link vm wit cap) 0 s)
    (args : s.regs 5 = vm ∧ s.regs 12 = word k ∧ s.regs 22 = wit ∧ s.regs 7 = 24)
    (many : 2 ≤ k ∧ k < 2 ^ 60) (even : link &&& ~~~1 = link)
    (deep : 8 ≤ e ∧ e + 520 ≤ depth)
    (engine : Span (fun x => p.readable x ∧ I x) vm 440) (align : vm.toNat % 8 = 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * k)) (rowsAligned : wit.toNat % 8 = 0)
    (held : SliceAt (fun x => p.readable x ∧ I x) s.mem (vm + 392) program)
    (first_ : SliceAt (fun x => p.readable x ∧ I x) s.mem (lastRow wit k) control)
    (second : SliceAt (fun x => p.readable x ∧ I x) s.mem (lastRow wit (k - 1)) script)
    (limit : (readLE s.mem (lastRow wit k + 16) 8).toNat < 2 ^ 63) (wide : program.length = 32)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : checkCost H fee control ≤ H.room s.mem)
    (refused : ∀ t, verifyScriptPath program control script ≠ true → t.regs 10 ≠ 0 →
      Stopped p H sp g link depth I s.mem (checkCost H fee control) t → Served p lib post t)
    (agreed : ∀ t, verifyScriptPath program control script = true → t.regs 10 = 0 →
      InVerify p H sp g depth I s.mem s.mem (verify + 2280)
        (leafed (readLE s.mem (lastRow wit (k - 1)) 8) (word script.length)
          (readLE s.mem (lastRow wit (k - 1) + 16) 8) k (entered link vm wit cap))
        (checkCost H fee control) t →
      UInt8.ofBitVec (t.mem (sp + 273)) = control.headD 0 &&& 0xfe → Served p lib post t) :
    Served p lib post s := by
  have row1 := WitnessKeyPath.lastRow_span rows (by omega : 0 < k)
  have row2 : Span (fun x => p.readable x ∧ I x) (lastRow wit (k - 1)) 24 :=
    rows.field (24 * (k - 1 - 1)) 24 (by omega)
  refine .block (parseCall code h args many row1 (WitnessKeyPath.lastRow_aligned rowsAligned))
    fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
  have inner := ht.locals.frame
  refine (blockRun (D := depth) (bytes := control) (tools.now inner) ht.pc (by
      rw [ht.stack, ht.thread]
      exact (inner.enter (d := depth) (top := 32) (Nat.le_refl _) (by dsimp only; decide)).rebase)
    ht.locals.cached (by omega) (by rw [t1]; decide)
    (by
      rw [t10, t11, first_.size, ht.stack]
      exact first_.arg inner (Nat.le_refl _) (by dsimp only; decide) t12)
    (by rw [t12]; exact limit) (by omega) (by
      have := ht.locals.effect.grown.room
      have := le_checkCost (H := H) (fee := fee) (control := control)
      omega)).bind fun u ⟨back, verdict, regs, effect⟩ => ?_
  have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  refine RV64.Served.block (storeParts code hu) fun v ⟨hv, v10, v6, v8⟩ => ?_
  refine RV64.Served.block (copyParts (r := u.regs) code hv v10 v6) fun x ⟨w, hx, xr⟩ => ?_
  rw [v8] at hx
  have x8 := (xr 8 (by decide)).trans v8
  have link_ : ((0, 8, link) : Nat × Nat × Word) ∈
      parts u.regs w (counted link vm wit cap k) := by simp
  by_cases bad : u.regs 8 = 0
  swap
  · rw [ite_eq_right bad] at hx
    refine RV64.Served.block (parseRefused code hx link_ even)
      fun y ⟨⟨y1, y2, y27, ym⟩, y10, _⟩ => ?_
    refine refused y (fun ok => bad (verdict.mpr (commits_parses ok))) (by rwa [y10, x8]) ⟨y1, y2,
      y27, ?_⟩
    rw [ym]
    exact (hx.locals.forget (List.forall_mem_nil _)).weaken (by
      have := le_checkCost (H := H) (fee := fee) (control := control)
      omega)
  rw [ite_eq_left bad] at hx
  obtain ⟨cb, parsed, -⟩ := verdict.mp bad
  obtain ⟨n, small, size⟩ := (ControlBlock.parse_isSome_iff control).mp (by rw [parsed]; rfl)
  replace small : n ≤ 128 := small
  replace regs := regs bad
  rw [t10, t12, ht.locals.frame.read (b := readLE s.mem (lastRow wit k) 8) (n := 1) (by
    have one := first_.span.field 0 1 (by omega)
    rw [show readLE s.mem (lastRow wit k) 8 + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at one
    exact one.mono fun _ h => h.2)] at regs
  have nodes : (control.length - 33) / 32 = n := by omega
  have cost_ : checkCost H fee control = fee + H.charge 24 + commitCost H fee n := by
    rw [checkCost, nodes]
  rw [cost_] at room refused agreed
  refine RV64.Served.block (commitCall code hx many engine align row2
    (WitnessKeyPath.lastRow_aligned rowsAligned)) fun y ⟨hy, y1, y10, y11, y12, y13, y14, y15,
      y16⟩ => ?_
  replace y10 := (y10.trans (xr 10 (by decide))).trans v10
  have inner := hy.locals.frame
  have c1 : vm + 400 = vm + 392 + 8 := by rw [BitVec.add_assoc]; rfl
  have c2 : vm + 408 = vm + 392 + 16 := by rw [BitVec.add_assoc]; rfl
  rw [c1, held.size] at y12
  rw [c2] at y13
  rw [second.size] at y15
  refine (commitRun (D := depth) (n := n) (key := (control.drop 1).take 32)
    (proof := control.drop 33) (program := program) (script := script)
    (parity := control.headD 0 &&& 1 == 1) (v := control.headD 0 &&& 0xfe) (tools.now inner)
    ⟨vector.1, vector.2.1, vector.now inner⟩ hy.pc (by
      rw [hy.stack, hy.thread]
      exact (inner.enter (d := depth) (top := 64) (Nat.le_refl _) (by dsimp only; decide)).rebase)
    hy.locals.cached (by omega) (by rw [y1]; decide)
    (by
      rw [y10, hy.stack]
      exact parsedFields hy (fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem)))) (Nat.le_refl _)
        first_ size limit regs)
    (by
      rw [y11, y12, y13, hy.stack]
      exact held.arg inner (Nat.le_refl _) (by dsimp only; decide) rfl)
    (by
      rw [y14, y15, y16, hy.stack]
      exact second.arg inner (Nat.le_refl _) (by dsimp only; decide) rfl)
    (by rw [List.length_take, List.length_drop]; omega) (by rw [List.length_drop]; omega) (by omega)
    (by omega) short (by have := hy.locals.effect.grown.room; omega)).bind
    fun z ⟨back, verdict, effect⟩ => ?_
  have hz := hy.reply y1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [← commits_iff size small wide] at verdict
  by_cases ok : z.regs 10 = 0
  · have version : UInt8.ofBitVec (z.mem (sp + 273)) = control.headD 0 &&& 0xfe := by
      have fields := parsedFields (e := depth) hz
        (fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem)))) (Nat.le_refl _) first_ size limit
        regs
      have leaf := fields.leaf
      rwa [BitVec.add_assoc] at leaf
    refine agreed z (verdict.mp ok) ok ?_ version
    rw [second.size] at hz
    exact (hz.forget leafed_sub).weaken (by omega)
  refine RV64.Served.block (commitRefused code hz ok (by simp) even)
    fun y ⟨⟨y1, y2, y27, ym⟩, y10, _⟩ => ?_
  refine refused y (fun yes => ok (verdict.mpr yes)) (by rwa [y10]) ⟨y1, y2, y27, ?_⟩
  rw [ym]
  exact (hz.locals.forget (List.forall_mem_nil _)).weaken (by omega)

end BtcLean.Impl.ISA.RV64.WitnessTree
