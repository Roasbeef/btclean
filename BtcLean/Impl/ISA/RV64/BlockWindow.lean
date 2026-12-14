import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.Region

/-!
  # Block execution inside a large loaded symbol

  Materializing the full EvalScript array in every block decode can
  exhaust the elaborator. The tactic proposes up to 64 bytes starting
  at the current PC. The kernel checks the slice and the block decode
  independently, then uses the usual permission-checked block rule.

  Checked claims:
  * A block decoded in a prefix of the remaining image gives a finite
    checked trace from the corresponding PC in the original symbol.
  * The region may be shorter than 64 bytes at the end of the image.
    A block that needs more bytes fails to decode.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The executable region at an even in-bounds offset supplies the
checked steps of any complete block decoded inside that region. -/
theorem checkedWindow {base : Word} {code : Array (BitVec 8)} {m : Memory}
    {p : Permissions}
    (mapped : Text.Mapped base code m) (ex : TextAccess p base code.size)
    (off : Nat) (bytes : Array (BitVec 8))
    (eq : bytes = region code off 64)
    (b : Block) (decoded : decodeBlock bytes [] 0 64 = some b)
    {r : Nat → Word} {post : State → Prop}
    (even : off % 2 = 0) (inside : off < code.size)
    (ok : b.checkedPre (some p) (fun s => CheckedArrives p s post) post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  have localCode : Text.Mapped (base + BitVec.ofNat 64 off) bytes m :=
    eq.symm ▸ region_mapped mapped off 64
  have run := @checked_arrives_block _ _ _ localCode [] 0 64 b decoded p r post (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at run
  refine run ?_ ok
  rw [eq]
  obtain ⟨aligned, bound, fetch⟩ := ex
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega), Nat.add_mod, aligned, even]
  · apply Span.field (show Span p.executable base code.size from ⟨bound, fetch⟩)
    simp only [region, List.size_toArray, List.length_take, List.length_drop, Array.length_toList]
    omega

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

open Lean Meta Elab Tactic in
/-- Follow one checked block in a large symbol using the current PC
to select the region. The arguments give the image and its access proof. -/
elab "rv_window " mapping:ident ex:ident : tactic => withMainContext do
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
  let some block := decodeBlock segment [] 0 64 | throwError "no complete block at offset {off}"
  let literal := toExpr segment
  let access ← Term.elabTerm ex none
  let term ← quoteBlock block
  let cert ← mkEqRefl (← mkAppM ``Option.some #[term])
  let rule ← mkAppM ``checkedWindow #[mapped, access, toExpr off, literal, ← mkEqRefl literal,
    term, cert]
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
