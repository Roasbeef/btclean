import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPieces

/-!
  # The copy of the script code in CHECKMULTISIG on RV64

  The loop at +10588 copies one byte at a time. X12 is the source, X15 the
  destination and X11 the end of the destination.

  Checked claims:
  * The loop copies the whole script code and changes no other byte.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {slot data : Word} {r : Nat → Word} {n i : Nat}

/-- The registers of one iteration. -/
private structure Loop (r : Nat → Word) (slot data : Word) (n i : Nat) : Prop where
  source : r 12 = data + word i
  dest : r 15 = slot + word i
  stop : r 11 = slot + word n

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (linked : Linked p heap) (reg : Loop r slot data n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : Span p.readable data n) (write : Span p.writable slot n) :
    CheckedArrives p ⟨evalEntry + 10588, r, heap⟩ (fun t =>
      t.pc = (if i + 1 = n then evalEntry + 10604 else evalEntry + 10588) ∧
      (∃ v : Word, v.truncate 8 = heap (data + word i) ∧
        t.mem = storeLE 1 heap (slot + word i) v) ∧
      Loop t.regs slot data n (i + 1) ∧ ∀ j ∉ [12, 14, 15], t.regs j = r j) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨source, dest, stop⟩ := reg
  have access : DataAccess p.readable (data + word i) 1 :=
    ⟨Nat.mod_one _, read.field i 1 (by omega)⟩
  have own : DataAccess p.writable (slot + word i) 1 :=
    ⟨Nat.mod_one _, write.field i 1 (by omega)⟩
  rw [show evalEntry + 10588 = Part.body.base + 200 by decide]
  have next : word i + 1#64 = word (i + 1) := X86.Counts.add i 1
  rv_steps 1 linked ex linked [source, dest, stop]
  rv_steps 1 linked ex linked [source, dest, stop, next, bne,
    same_place slot (i := i + 1) (j := n) (by omega) (by omega)]
  have pc : (if (!decide (i + 1 = n)) = true then Part.body.base + 200#64
      else Part.body.base + 216#64) =
      if i + 1 = n then evalEntry + 10604 else evalEntry + 10588 := by
    by_cases h : i + 1 = n
    · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      decide
    · simp only [h, ↓reduceIte, decide_false, Bool.not_false]
      decide
  refine ⟨_, .refl, pc, ⟨_, ?_, rfl⟩, ⟨rfl, rfl, stop⟩, fun j out => ?_⟩
  · simp [readLE]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp [put_apply, out.1, out.2.1, out.2.2]

/-- From a nonempty range the loop ends with a complete copy. -/
theorem copyLoop (linked : Linked p m) (source : r 12 = data) (dest : r 15 = slot)
    (stop : r 11 = slot + word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : Span p.readable data n) (write : Span p.writable slot n)
    (apart : DisjointRead slot n data n) :
    CheckedArrives p ⟨evalEntry + 10588, r, m⟩ (fun t => t.pc = evalEntry + 10604 ∧
      ByteCopy m t.mem slot data n n ∧ ∀ j ∉ [12, 14, 15], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨evalEntry + 10588, r, m⟩ t ∧
      t.pc = (if i = n then evalEntry + 10604 else evalEntry + 10588) ∧
      ByteCopy m t.mem slot data n i ∧ Loop t.regs slot data n i ∧
      ∀ j ∉ [12, 14, 15], t.regs j = r j by
    obtain ⟨t, path, pc, copied, -, kept⟩ := this n le_rfl
    exact ⟨t, path, pc.trans (ite_eq_left rfl), copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, .start,
      ⟨source.trans (BitVec.add_zero _).symm, dest.trans (BitVec.add_zero _).symm, stop⟩,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, heap⟩, path, pc, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = evalEntry + 10588 := pc.trans (ite_eq_right (by omega))
    obtain ⟨t, step, pc', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (linked.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', ?_, reg', fun j out => (kept' j out).trans (kept j out)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
