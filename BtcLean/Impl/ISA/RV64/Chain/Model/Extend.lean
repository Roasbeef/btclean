import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.WitnessMagic
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # More inputs

  A run may have more inputs than another one. What holds of the inputs of the
  smaller run also holds in the larger one.

  Checked claims:
  * `Constant.extend`, `BtcdTypes.extend`, `MerkleTypes.extend`,
    `Globals.extend`, `WitnessMagic.extend` and `Holds.extend`: constants and
    layouts stay in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- All inputs of `S` are inputs of `S'` with the same values. -/
def Extend (S S' : Given) : Prop := ∀ x, S.I x → S'.I x ∧ S'.start x = S.start x

variable {G : Program} {S S' : Given}

/-- A constant stays in memory. -/
theorem Constant.extend {a : Word} {bytes : Array (BitVec 8)} (h : Constant S a bytes)
    (more : Extend S S') : Constant S' a bytes where
  own x hit := (more x (h.own x hit)).1
  mapped i lt := (more _ (h.own _ (hits_offset lt))).2.trans (h.mapped i lt)

/-- A byte string stays in memory. -/
theorem Text.extend {d : Word} {bytes : List UInt8} (h : Text G S d bytes)
    (more : Extend S S') : Text G S' d bytes where
  shown := h.shown
  own x hit := (more x (h.own x hit)).1
  value i lt := (more _ (h.own _ (hits_offset lt))).2.trans (h.value i lt)

/-- A layout stays in memory. -/
theorem Holds.extend {a : Nat} {l : List (BitVec 8)} (h : Holds S a l) (more : Extend S S') :
    Holds S' a l :=
  ⟨h.1, fun j lt => ⟨(more _ (h.2 j lt).1).1, (more _ (h.2 j lt).1).2.trans (h.2 j lt).2⟩⟩

/-- The type descriptors stay in memory. -/
theorem BtcdTypes.extend (h : BtcdTypes S) (more : Extend S S') : BtcdTypes S' where
  bigInt := Constant.extend h.bigInt more
  word := Constant.extend h.word more
  limb := Constant.extend h.limb more
  ruleError := Constant.extend h.ruleError more
  hash := Constant.extend h.hash more
  time := Constant.extend h.time more
  int64 := Constant.extend h.int64 more
  blockNode := Constant.extend h.blockNode more

/-- So do those of the merkle root. -/
theorem MerkleTypes.extend (h : MerkleTypes S) (more : Extend S S') : MerkleTypes S' where
  branches := Constant.extend h.branches more
  byte := Constant.extend h.byte more
  bool := Constant.extend h.bool more
  txPointer := Constant.extend h.txPointer more
  txBox := Constant.extend h.txBox more

/-- So do the constants of the block checks. -/
theorem Globals.extend (h : Globals G S) (more : Extend S S') : Globals G S' where
  ruleError := Constant.extend h.ruleError more
  limits := Constant.extend h.limits more
  limitsShown := h.limitsShown
  scripts := Constant.extend h.scripts more
  scriptsShown := h.scriptsShown
  zeroHash := Text.extend h.zeroHash more

/-- So does the header of a witness commitment. -/
theorem WitnessMagic.extend (h : WitnessMagic G S) (more : Extend S S') : WitnessMagic G S' where
  shown := h.shown
  own x hit := (more x (h.own x hit)).1
  data := (read_agree fun x hit =>
    (more x (h.own x ((show Part (0xa71ac0#64, 8) _ by region) x hit))).2).trans h.data
  size := (read_agree fun x hit =>
    (more x (h.own x ((show Part (0xa71ac8#64, 8) _ by region) x hit))).2).trans h.size
  text := Text.extend h.text more

end BtcLean.Impl.ISA.RV64.Chain.Model
