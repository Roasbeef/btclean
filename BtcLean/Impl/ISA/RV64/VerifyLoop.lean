import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.RV64.LoopCalls
import BtcLean.Impl.ISA.RV64.VerifyBool

/-!
  # abstractVerify in btcd's RV64 script loop

  The dispatcher calls abstractVerify for OP_VERIFY, with the record of the
  opcode and the error code 20. Other opcodes call it with other codes. The
  proof covers every record and every code, because the loop only looks at
  whether there is an error.

  Checked claims:
  * abstractVerify does what the Script rule says about the top item, also for
    an empty stack.
  * The call for OP_VERIFY meets the contract of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (ScriptError)
open BtcLean.Script.Interpreter (verifyTop)

variable {j : Job} {lib : Library} {code : Word}

/-- abstractVerify removes a true item and returns an error otherwise. -/
theorem verify_served (link : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib)
    (deep : 232 ≤ j.need)
    (price : ∀ n ≤ 29, j.H.charge 24 + j.H.charge n + j.H.charge 24 ≤ j.fee)
    (e : ScriptError) {v : Visit} {s : State}
    (entered : Entered j v btcdRV64AbstractVerifyBase (verifyArgs code) s) :
    Served j.p lib (fun t => Back s t ∧ After j v s.mem (verifyTop e v.st) (t.regs 10) t.mem)
      s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨rfl, even, stack, thread, ⟨rec, vm, -⟩, given⟩ := entered
  dsimp only at even stack thread rec vm given
  have start : After (j.pay 0) v m (.ok v.st) 0 m :=
    ⟨.refl, rfl, fun _ => False, v.conds, v.room, fun _ no => no.elim, .inl ⟨rfl, rfl⟩,
      by simp only [or_false]; exact given.holds⟩
  have free : Given (j.pay 0) v m := { given with enough := Nat.zero_le _ }
  obtain ⟨-, J, items, eq, stage, st, same, finish⟩ := After.second free start
  have few : items.length ≤ 1000 := by
    have := given.small
    rw [eq, List.length_map] at this
    omega
  have deep1 : j.need ≤ v.a.depth := given.area.1
  have extra : j.extra (v.join J).I m :=
    j.steady _ _ _ _ given.extra fun x mem => ⟨.inl mem, rfl⟩
  have place : (⟨r 2, v.a.depth, 48⟩ : StackArea) = v.a := by rw [stack, ← given.area.2]
  refine verifyBool (op := v.op) (cost := j.fee) (d := v.a.depth) (link (v.join J) m extra)
    ⟨rfl, even, thread, place ▸ stage⟩ (by omega) st few rec vm price given.enough
    fun ⟨_, r1, m1⟩ back spent value => .done ⟨back, ?_⟩
  dsimp only at spent value ⊢
  rw [stack] at spent
  exact (finish e j.fee j.fee _ _ (by change 0 + j.fee ≤ j.fee; omega)
    (spent.wider (depth_cells _ _) le_rfl) value).2

/-- The call of the dispatcher for OP_VERIFY follows the Script rule. -/
theorem verify_runs (link : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib)
    (deep : 232 ≤ j.need)
    (price : ∀ n ≤ 29, j.H.charge 24 + j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Runs j lib btcdRV64AbstractVerifyBase (verifyArgs 20) 105 := by
  rintro v s name entered
  have := (entered.given.executed (by rw [name]; rfl)).2
  rw [name] at this
  rw [this]
  exact verify_served link deep price .verify entered

end BtcLean.Impl.ISA.RV64.Loop
