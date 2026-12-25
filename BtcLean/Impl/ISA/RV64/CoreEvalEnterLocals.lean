import BtcLean.Impl.ISA.RV64.CoreEvalCallData
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode

/-!
  # The last part of the prologue of EvalScript on RV64

  A nonempty script leads to the top of the loop. The function sets the
  counters and the pointers that the loop passes to the script reader. An
  empty script leads to the common exit with success.

  Checked claims:
  * `enterLocals`: the loop starts with all local variables.
  * `enterEmpty`: an empty script writes the status for success. There is
    nothing to release.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp err data stop : Word} {r : Nat → Word}

/-- The local variables that the last part sets. -/
def localCells (sp : Word) : List (Word × Nat × Word) :=
  [(24#64, 8, sp + 312#64), (32#64, 8, sp + 204#64), (40#64, 8, sp + 208#64),
    (64#64, 8, 18446744073449405968#64), (72#64, 8, 0), (96#64, 8, 0)]

/-- Their slots. -/
def localSlots : List (Word × Nat) := [(24#64, 24), (64#64, 16), (96#64, 8)]

/-- The counters and the pointers for the script reader are set. -/
theorem enterLocals (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (first : r 15 = data) (last : r 27 = stop) (more : data.toNat < stop.toNat) :
    CheckedArrives p ⟨evalEntry + 1122, r, m⟩ (fun t =>
      t.pc = evalEntry + 372 ∧ (∀ j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 27], t.regs j = r j) ∧
      t.regs 23 = 0 ∧ t.regs 24 = 18446744073709551615#64 ∧
      Changes (spots sp localSlots) m t.mem ∧ Cells t.mem sp (localCells sp)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1122 = Piece.loop.base + 886 by decide]
  have test : decide (data.toNat < stop.toNat) = true := decide_eq_true more
  rv_steps 1 linked ex room [first, last, test] 106 890
  rv_steps 6 linked ex room [top] 136
  refine ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, by rv_spots, ?_⟩
  simp only [Cells, localCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  rv_norm [and_self]

/-- An empty script is accepted at once. -/
theorem enterEmpty (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (first : r 15 = data) (last : r 27 = data) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = 0) (altEnd : readLE m (sp + 344#64) 8 = 0)
    (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 1122, r, m⟩ (fun t =>
      t.pc = evalEntry + 538 ∧ (∀ j ∈ [2, 3, 4], t.regs j = r j) ∧ t.regs 25 = 0 ∧
      t.regs 26 = 0 ∧ t.regs 8 = 1 ∧ t.mem = storeLE 4 m err 0) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1122 = Piece.loop.base + 886 by decide]
  rv_steps 1 linked ex room [first, last, lt_irrefl] 106 890
  rv_steps 2 linked ex room [top, errAt, alt, altEnd] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
