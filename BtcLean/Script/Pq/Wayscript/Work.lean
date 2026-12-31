import BtcLean.Script.Pq.Wayscript.Conservation
import BtcLean.Script.Spend.ScriptPathSpend

/-!
  # Bounding consuming reads by the original witness

  The work unit is an operand byte or one token attempt. The meter
  counts full input lengths even if a comparison short-circuits or a
  check fails early. It ignores length metadata, data movement, parsing
  inside a token and the internal work of the cryptographic primitives.

  Checked claims:
  * `run_bound` counts through the first error or final truth check.
  * `execute_bound` covers the pre-scan and initial resource limits too.
  * `verifyOutput_bound` and `verifyInput_bound` bound both meters using
    the serialized witness fetched from the transaction itself.
-/

namespace BtcLean.Script.Pq.Wayscript.Destructive

/-- A run reads at most the large bytes it starts with, attempts at most
one token per script byte and sees at most three small operands per attempt
plus one small item in the final truth check. -/
def Report.Bounded (r : Report) (bytes script : Nat) : Prop :=
  r.largeBytes ≤ bytes ∧ r.steps ≤ script ∧
    r.operandBytes ≤ r.largeBytes + 1560 * r.steps + 520

/-- The tight large-byte bound and a conservative linear bound including
small operands. Both include one unit per attempted token. -/
def Report.WithinWitness (r : Report) (w : Nat) : Prop :=
  r.largeBytes + r.steps ≤ w ∧ r.operandBytes + r.steps ≤ 1561 * w

private theorem finish_bound (s : ExecState) :
    (finish s).Bounded (live List.length s) 0 := by
  unfold finish
  split
  · simp [Report.Bounded]
  · split
    · rename_i x hx
      simp only [Report.Bounded, live, hx, mass, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, weight]
      split <;> omega
    · simp [Report.Bounded]

private theorem operands_length (tok : Token) (s : ExecState) :
    (operands tok s).length ≤ 3 := by
  unfold operands
  split
  · have h : arity (Opcode.ofByte tok.opcode) ≤ 3 := by
      cases Opcode.ofByte tok.opcode <;> simp [arity]
    simp only [List.length_take]
    omega
  · simp

private theorem small_allowance (xs : List (List UInt8)) :
    (xs.map List.length).sum ≤ mass List.length xs + 520 * xs.length := by
  unfold mass
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : x.length ≤ weight List.length x + 520 := by
      unfold weight
      split <;> omega
    omega

private theorem reads_le (tok : Token) (s : ExecState) :
    reads List.length tok s ≤ live List.length s := by
  have sub : (operands tok s).Sublist s.stack := by
    unfold operands
    split
    · exact List.take_sublist _ _
    · simp
  exact le_trans ((sub.map (weight List.length)).sum_le_sum (fun _ _ => Nat.zero_le _))
    (Nat.le_add_right _ _)

private theorem record_bound {r : Report} {tok : Token} {s : ExecState} {n k : Nat}
    (hc : r.largeBytes + reads List.length tok s ≤ live List.length s)
    (hr : r.Bounded k n) :
    (r.record tok s).Bounded (live List.length s) (n + 1) := by
  have hs := small_allowance (operands tok s)
  have hl := operands_length tok s
  unfold Report.Bounded at *
  simp only [Report.record, reads] at *
  omega

/-- For every suffix starting in a fitting state the report satisfies all
three bounds, even when the last attempted token fails. -/
theorem run_bound {ctx : Context} (hv : ctx.sigVersion = .tapscript)
    (rest : List UInt8) (offset : Nat) (s : ExecState) (hs : Fits s) :
    (run ctx rest offset s).Bounded (live List.length s) rest.length := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest offset s with
  | _ n ih =>
    cases rest with
    | nil =>
      subst n
      rw [run]
      exact finish_bound s
    | cons op tail =>
      rw [run]
      cases ht : Token.read op tail with
      | none =>
        simp only [List.length_cons] at hn
        simp [Report.Bounded, ← hn]
      | some pair =>
        obtain ⟨tok, after⟩ := pair
        have less := Token.read_progress ht
        rw [hn] at less
        simp only
        cases h : step ctx tok (offset + tok.byteSize) s with
        | error e =>
          simp only
          subst n
          rw [List.length_cons]
          apply record_bound (k := 0)
          · simpa using reads_le tok s
          · simp [Report.Bounded]
        | ok t =>
          simp only
          obtain ⟨hf, hc⟩ := step_conservation List.length hv hs h
          have hr := ih after.length less after (offset + tok.byteSize) t hf rfl
          have ha := hr.1
          have hw := record_bound (tok := tok) (s := s) (by omega) hr
          exact ⟨hw.1, by have := hw.2.1; omega, hw.2.2⟩

private theorem initial_fits {stack : List (List UInt8)} (budget : Nat)
    (hc : ¬1000 < stack.length)
    (hl : ¬stack.any (fun x => decide (6000 < x.length)) = true) :
    Fits (.initial stack budget) := by
  have hz : mass oversized stack = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    have hm : ¬6000 < x.length := fun h =>
      hl (List.any_eq_true.mpr ⟨x, hx, decide_eq_true h⟩)
    simp [weight, oversized, hm]
  exact ⟨by simp [ExecState.initial]; omega, by simpa [live, ExecState.initial, mass] using hz⟩

/-- The bytes read from large arguments never exceed their initial total
and token attempts never exceed the script length, for any checker, budget
and verdict. -/
theorem execute_bound (checker : SignatureChecker) (budget : Nat) (script : List UInt8)
    (stack : List (List UInt8)) :
    (execute checker budget script stack).Bounded (mass List.length stack) script.length := by
  unfold execute
  split
  · simp [Report.Bounded]
  · simp [Report.Bounded]
  · split
    · simp [Report.Bounded]
    · rename_i hc
      split
      · simp [Report.Bounded]
      · rename_i hl
        exact run_bound rfl script 0 _ (initial_fits budget hc hl)

private theorem witness_room {w xs : List (List UInt8)} {ctrl script : List UInt8}
    {proof : MerkleProof} (hp : MerkleProof.parse ctrl = some proof)
    (hw : (Taproot.stripAnnex w).reverse = ctrl :: script :: xs) :
    mass List.length xs + script.length + 1 ≤ witnessSerializedSize w := by
  have sub : (Taproot.stripAnnex w).Sublist w := by
    unfold Taproot.stripAnnex
    split
    · exact List.dropLast_sublist w
    · exact List.Sublist.refl _
  have hlen := (sub.map List.length).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hrev := congrArg (fun ys : List (List UInt8) => (ys.map List.length).sum) hw
  simp only [List.map_reverse, List.sum_reverse, List.map_cons, List.sum_cons] at hrev
  have hm : mass List.length xs ≤ (xs.map List.length).sum := by
    clear hw hrev
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
      simp only [mass, List.map_cons, List.sum_cons] at *
      exact Nat.add_le_add (by unfold weight; split <;> omega) ih
  have hc : 0 < ctrl.length := by
    obtain ⟨_, _, rfl, _⟩ := (MerkleProof.parse_eq_some_iff _ _).mp hp
    simp
  have := sum_length_le_witnessSerializedSize w
  omega

/-- Both work bounds hold for the actual serialized witness, with the annex,
control block and script removed exactly as in the P2MR spend rule. -/
theorem verifyOutput_bound (ctx : SpendContext) (root : List UInt8) :
    (verifyOutput ctx root).WithinWitness
      (witnessSerializedSize (ctx.tx.inputWitness ctx.index)) := by
  unfold verifyOutput
  dsimp only
  split
  · rename_i ctrl script xs hw
    split
    · simp [Report.WithinWitness]
    · rename_i proof hp
      split
      · simp [Report.WithinWitness]
      · split
        · simp [Report.WithinWitness]
        · have room := witness_room hp hw
          have close : ∀ checker budget, (execute checker budget script xs).WithinWitness
              (witnessSerializedSize (ctx.tx.inputWitness ctx.index)) := by
            intro checker budget
            have hr := execute_bound checker budget script xs
            unfold Report.Bounded at hr
            unfold Report.WithinWitness
            omega
          exact close _ _
  · simp [Report.WithinWitness]

/-- For every transaction input, even a rejected one, the experimental
interpreter's large reads plus token attempts fit in the serialized witness.
Including small operands costs at most 1,561 units per witness byte. -/
theorem verifyInput_bound (ctx : SpendContext) :
    (verifyInput ctx).WithinWitness (witnessSerializedSize (ctx.tx.inputWitness ctx.index)) := by
  unfold verifyInput
  repeat' first | exact verifyOutput_bound _ _ | split | simp [Report.WithinWitness]

end BtcLean.Script.Pq.Wayscript.Destructive
