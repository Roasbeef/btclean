import BtcLean.Impl.ISA.RV64.BlockWindow

/-!
  # Block execution up to a chosen offset

  A byte loop has a contract that starts at its first instruction. The code
  before the loop falls through to it, so the usual block would run into the
  loop. This tactic ends the block at a given offset of the image. It checks
  the same facts as the tactic without an end.

  Checked claims:
  * A block that ends at a join gives a finite checked trace from the
    corresponding PC in the original symbol.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The region at an offset supplies the checked steps of a block that ends at
one of the given joins. -/
theorem checkedJoin {base : Word} {code : Array (BitVec 8)} {m : Memory} {p : Permissions}
    (mapped : Text.Mapped base code m) (ex : TextAccess p base code.size) (off : Nat)
    (bytes : Array (BitVec 8)) (eq : bytes = region code off 64) (joins : List Nat) (b : Block)
    (decoded : decodeBlock bytes joins 0 64 = some b) {r : Nat → Word} {post : State → Prop}
    (even : off % 2 = 0) (inside : off < code.size)
    (ok : b.checkedPre (some p) (fun s => CheckedArrives p s post) post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  have localCode : Text.Mapped (base + BitVec.ofNat 64 off) bytes m :=
    eq.symm ▸ region_mapped mapped off 64
  have run := @checked_arrives_block _ _ _ localCode joins 0 64 b decoded p r post (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at run
  refine run ?_ ok
  rw [eq]
  obtain ⟨aligned, bound, fetch⟩ := ex
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply Span.field (show Span p.executable base code.size from ⟨bound, fetch⟩)
    simp only [region, List.size_toArray, List.length_take, List.length_drop, Array.length_toList]
    omega

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

open Lean Meta Elab Tactic in
/-- Follow one checked block that ends at the given offset of the image. -/
elab "rv_until " mapping:ident ex:ident stop:num : tactic => withMainContext do
  let mapped ← Term.elabTerm mapping none
  let ty := (← instantiateMVars (← inferType mapped)).consumeMData
  unless ty.isAppOfArity ``Text.Mapped 3 do throwError "expected a linked mapping"
  let code := ty.getAppArgs[1]!
  let target := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless target.isAppOfArity ``CheckedArrives 3 do throwError "expected a checked arrival"
  let state ← whnf target.getAppArgs[1]!
  unless state.isAppOf ``BtcLean.Impl.Btcd.RiscV.State.mk do
    throwError "expected an explicit machine state"
  let off ← blockOffset state.getAppArgs[0]! ty.getAppArgs[0]!
  let bytes ← unsafe evalExpr (Array (BitVec 8)) (← inferType code) code
  let segment := bytes.extract off (off + 64)
  let joins := [stop.getNat - off]
  let some block := decodeBlock segment joins 0 64 | throwError "no complete block at offset {off}"
  let literal := toExpr segment
  let access ← Term.elabTerm ex none
  let term ← quoteBlock block
  let cert ← mkEqRefl (← mkAppM ``Option.some #[term])
  let rule ← mkAppM ``checkedJoin #[mapped, access, toExpr off, literal, ← mkEqRefl literal,
    toExpr joins, term, cert]
  replaceMainGoal (← (← getMainGoal).apply rule)
  evalTactic (← `(tactic| decide))
  evalTactic (← `(tactic| decide +kernel))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Block.checkedPre, Allowed, Need.trivial,
      Need.some, true_and]))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Block.pre, execute, reg, put_apply,
      ↓reduceIte, State.pc, State.regs, State.mem, addZero, zeroAdd,
      BitVec.add_assoc, BitVec.reduceAdd]))

end BtcLean.Impl.ISA.RV64
