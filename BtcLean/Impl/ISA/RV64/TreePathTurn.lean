import BtcLean.Impl.ISA.RV64.TreePathCarry
import BtcLean.Impl.ISA.RV64.TreePathEarly
import BtcLean.Impl.ISA.RV64.WitnessItems
import BtcLean.Impl.ISA.Spend.ScriptPathItems

/-!
  # The call of verifyWitnessProgram for a Taproot script path on RV64

  Step has called verifyWitnessProgram for a witness with a script and a control
  block, with or without an annex.

  Checked claims:
  * If the rule of Script decides the spend before it runs the script, every run
    returns this verdict to Step.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (InVerify upper verify)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Called KeyPassed contextRun keptOf lastRow)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main data cap wit : Word} {depth below e fee most more i : Nat} {s : State}
  {witness inputs : List (List UInt8)} {key control script : List UInt8} {ok : Bool}

/-- The heap that verifyWitnessProgram takes at most before the script runs. -/
def treeCost (H : GoHeap) (fee more : Nat) (control : List UInt8) : Nat :=
  H.charge 72 + earlyCost H fee more control

/-- Every run returns the verdict of the rule, or reaches the preparation of the
script. The predicate `Q` names the inputs of the call. -/
theorem treeRuns {Q : Word → Prop} {link : Word} {post : State → Prop}
    (h : TreeOpened p lib H I m old g vm pair main data cap wit depth below e fee
      most more i witness inputs key control script)
    (more_ : ∀ x, I x → Q x) (same : ∀ x, I x → s.mem x = m x)
    (get : ∀ off k, off + k ≤ 440 ∧ (off + k ≤ 152 ∨ 384 ≤ off) →
      readLE s.mem (vm + word off) k = readLE m (vm + word off) k)
    (pc : s.pc = verify) (stack : s.regs 2 = base old) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (even : link &&& ~~~1 = link)
    (args : s.regs 10 = vm ∧ s.regs 11 = wit ∧ s.regs 12 = word witness.length)
    (frame : GoFrame p H ⟨base old, depth, 40⟩ g Q s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem)
    (own : GoOwned p H ⟨base old, depth, 40⟩ Q vm 440 s.mem)
    (cost : treeCost H fee more control ≤ H.room s.mem)
    (ended : ∀ t o, WitnessKeyPath.Filled p H (base old) g depth Q vm o wit (s.regs 13) link
        (stripAnnex witness).length witness.length s.mem t → ∀ u ok, earlyVerdict key control script = some ok →
      KeyPassed p H ⟨base old, depth, 40⟩ g Q vm o link (treeCost H fee more control) (ok = true)
        s.mem u → Served p lib post u)
    (runs : ∀ t o, WitnessKeyPath.Filled p H (base old) g depth Q vm o wit (s.regs 13) link
        (stripAnnex witness).length witness.length s.mem t → ∀ u, earlyVerdict key control script = none →
      Rests p H (base old - word 384) g (depth - 384) (Joined Q vm o) t.mem
        (earlyCost H fee more control) u.mem →
      InVerify p H (base old - word 384) g (depth - 384) (Joined Q vm o) t.mem u.mem
        (verify + 2540) (leafed
          (readLE s.mem (lastRow wit ((stripAnnex witness).length - 1)) 8) (word script.length)
          (readLE s.mem (lastRow wit ((stripAnnex witness).length - 1) + 16) 8)
          (stripAnnex witness).length (entered link vm wit (s.regs 13))) 0 u →
      Served p lib post u) :
    Served p lib post s := by
  have now {b : Word × Array (BitVec 8)} (l : Linked p I m b) : Linked p Q s.mem b :=
    l.move more_ same
  obtain ⟨two, le, at1, at2⟩ := split_items h.split
  have few : 24 * witness.length ≤ 2 ^ 64 := by have := h.rows.1; omega
  obtain ⟨lt1, eq1⟩ := List.getElem?_eq_some_iff.mp at1
  obtain ⟨lt2, eq2⟩ := List.getElem?_eq_some_iff.mp at2
  -- An item in the later memory.
  have item (j : Nat) (hj : j < witness.length) :
      SliceAt (fun x => p.readable x ∧ Q x) s.mem
          (wit + word (24 * j)) witness[j] ∧
        (readLE s.mem (wit + word (24 * j) + 16) 8).toNat < 2 ^ 63 := by
    have size := h.sizes j hj
    have slice := h.items j hj
    have row := (h.rows.mono fun _ h => h.2).field (24 * j) 24 (by omega)
    change Span I (wit + word (24 * j)) 24 at row
    generalize wit + word (24 * j) = a at size slice row ⊢
    have w0 := Taproot.read_kept same (row.field 0 8 (by decide))
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at w0
    have w1 := Taproot.read_kept same (row.field 8 8 (by decide))
    have w2 := Taproot.read_kept same (row.field 16 8 (by decide))
    refine ⟨slice.moved (fun x h => same x h.2) (fun x h => ⟨h.1, more_ x h.2⟩) w0 w1 w2, ?_⟩
    exact (congrArg BitVec.toNat w2).trans_lt size
  have lastItem := item (witness.length - 1) (by omega)
  obtain ⟨annex, len, room, kept⟩ := keptOf (vm := vm) (by omega)
    (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]) lastItem.1
  have item1 := item _ lt1
  have item2 := item _ lt2
  rw [eq1] at item1
  rw [eq2] at item2
  generalize (stripAnnex witness).length = k at two le item1 item2 kept ended runs
  have prog := h.output.moved (heap := s.mem) (Q := fun x => p.readable x ∧ WitnessKeyPath.Wide
      Q vm x) (fun x h => same x h.2)
    (fun x h => ⟨h.1, .inl (more_ x h.2)⟩) (get 392 8 (by decide)) (by
      have k := get 400 8 (by decide)
      rwa [show vm + word 400 = vm + 392 + 8 by rw [BitVec.add_assoc]; rfl] at k) (by
      have k := get 408 8 (by decide)
      rwa [show vm + word 408 = vm + 392 + 16 by rw [BitVec.add_assoc]; rfl] at k)
  have wideOf {a : Word} {bytes : List UInt8}
      (s' : SliceAt (fun x => p.readable x ∧ Q x) s.mem a
        bytes) : SliceAt (fun x => p.readable x ∧ WitnessKeyPath.Wide
      Q vm x) s.mem a bytes :=
    ⟨s'.size, s'.room, s'.span.mono fun x h => ⟨h.1, .inl h.2⟩, s'.bytes⟩
  have row2 : lastRow wit (k - 1) = wit + word (24 * (k - 2)) := by
    rw [lastRow, show k - 1 - 1 = k - 2 by omega]
  have flags := get 0 4 (by decide)
  have base0 : vm + word 0 = vm := BitVec.add_zero vm
  have rows := h.rows.mono fun x h => (⟨h.1, more_ x h.2⟩ : p.readable x ∧ Q x)
  unfold treeCost at cost ended
  refine contextRun (e := e) (fee := fee) (most := most) (now h.program)
    (h.build.carry (less := depth) more_ same (by have := h.deep; omega)) pc frame
    cached own h.aligned.1 (by have := h.deep; omega)
    stack thread ret ⟨args.1, args.2.1, args.2.2, rfl⟩
    ⟨rfl, (get 400 8 (by decide)).trans h.found.2⟩
    (by rw [show readLE s.mem (vm + 392) 8 = _ from get 392 8 (by decide)]; exact h.found.1)
    ((get 384 8 (by decide)).trans h.version) ((get 82 1 (by decide)).trans h.unmarked)
    (by
      have active := h.active
      rw [← flags, base0] at active
      exact active)
    rows h.rowsAligned (by omega) kept (by omega) fun t o fill => ?_
  have small : ∀ x, I x → Joined Q vm o x :=
    fun x mem => .inl (.inl (more_ x mem))
  refine earlyRuns (e := e) (fee := fee) (most := most) (more := more) (program := key)
    (control := control) (script := script) fill frame own h.aligned.1
    (now h.program)
    (treeCarry h.tree small fun x mem => (fill.same x (.inl (more_ x mem))).trans (same x mem))
    (constantCarry h.vector more_ same) (h.leaf.carry more_ same) h.steady ⟨two, by omega⟩
    even h.deep (by
      have policy := h.policy
      rw [← flags, base0] at policy
      exact policy)
    ((get 80 2 (by decide)).trans h.plain) ⟨by have := rows.1; omega, fun i hi =>
      rows.2 i (by omega)⟩ h.rowsAligned prog (wideOf item1.1)
    (wideOf (by
      rw [row2]
      exact item2.1)) item1.2 (by
      rw [row2]
      exact item2.2) h.small h.size h.short cost
    (ended t o fill) (runs t o fill)

/-- The caller gets the verdict of the rule. -/
theorem treeCalled (h : TreeOpened p lib H I m old g vm pair main data cap wit depth below e fee
      most more i witness inputs key control script)
    (early : earlyVerdict key control script = some ok)
    (call : Called p H ⟨base old, depth, 392⟩ g I vm wit witness.length
      (treeCost H fee more control) m s) :
    Served p lib (fun t => ∃ o, KeyPassed p H ⟨base old, depth, 40⟩ g
      (fun x => I x ∨ upper ⟨base old, depth, 392⟩ x) vm o (btcdRV64EngineStepBase + 768)
      (treeCost H fee more control) (ok = true) s.mem t) s := by
  refine treeRuns h (fun _ => .inl) (fun x mem => call.head x (.inl mem))
    (fun off k fits => call.field off k fits.1 fits.2) call.pc call.stack call.thread call.link
    (by decide) call.args call.frame call.cached call.owned call.room
    (fun t o _ u v verdict passed => ?_) fun t o _ u none_ => ?_
  · rw [early] at verdict
    cases verdict
    exact .done ⟨o, passed⟩
  · rw [early] at none_
    cases none_

end BtcLean.Impl.ISA.RV64.WitnessTree
