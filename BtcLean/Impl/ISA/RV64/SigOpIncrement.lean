import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.Core.Count

/-!
  # The RV64 signature opcode increment

  A successful call to GetScriptOp leaves a four-byte opcode at
  the caller's stack pointer plus 12. The low word of the count
  accumulates the cost of this opcode before the loop tests the
  updated iterator.

  Checked claims:
  * For every current and previous opcode and both accuracy modes,
    the linked branches add exactly opcodeSigOps modulo 2^32.
  * These blocks retain the current opcode and all loop parameters.
  * A supplied map covers the opcode load and all fetched instructions.
-/

namespace BtcLean.Impl.ISA.RV64.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {base sp guard : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The caller keeps constants, references, accuracy flag, guard and
platform registers across the reader call and the count update. -/
def Held (sp guard : Word) (initial : Nat → Word) (accurate : Bool) (r : Nat → Word) : Prop :=
  r 2 = sp ∧ r 8 = 1 ∧ r 24 = 15 ∧ r 22 = (if accurate then 1 else 0) ∧
    r 19 = 28 ∧ r 20 = sp + 16 ∧ r 21 = sp + 12 ∧ r 23 = guard ∧ r 25 = initial 10 ∧
    r 3 = initial 3 ∧ r 4 = initial 4 ∧ r 26 = initial 26 ∧ r 27 = initial 27

/-- The update leaves the current opcode available to become the previous
opcode for the next iteration. -/
def Added (base sp guard : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (op : UInt8) (total : Nat) (t : State) : Prop :=
  t.pc = base + 124 ∧ Held sp guard initial accurate t.regs ∧ t.mem = m ∧
    t.regs 14 = word op.toNat ∧ t.regs 9 = sx (word total)

private theorem multi {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64SigOps.size))
    (hm : Mapped base coreRV64SigOps m)
    (keep : Held sp guard initial accurate r)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc)) (code : r 14 = word op.toNat) :
    ArrivesWith mode ⟨base + 192, r, m⟩ (Added base sp guard initial accurate m op
      (acc + if accurate ∧ 81 ≤ prev.toNat ∧ prev.toNat ≤ 96 then prev.toNat - 80 else 20)) := by
  have limit := keep.2.2.1
  have flag := keep.2.2.2.1
  rv_block hm
  rw [flag]
  cases accurate with
  | false =>
    rw [ite_eq_left (by decide)]
    rv_block hm
    rw [count]
    exact ⟨_, .refl, rfl, keep, rfl, code, addS acc 20⟩
  | true =>
    rw [ite_eq_right (by decide)]
    rv_block hm
    rw [limit, old, (classify prev).2.2.1]
    by_cases smallOp : 81 ≤ prev.toNat ∧ prev.toNat ≤ 96
    · have ok : small prev = true := decide_eq_true smallOp
      rw [ok, ite_eq_right (by decide : (!true) ≠ true),
        ite_eq_left smallOp]
      rv_block hm
      rw [old, count]
      exact ⟨_, .refl, rfl, keep, rfl, code, (precise prev acc ok).1⟩
    · have bad : small prev = false := decide_eq_false smallOp
      rw [bad, ite_eq_left (by decide : (!false) = true), ite_eq_right smallOp]
      rv_block hm
      rw [count]
      exact ⟨_, .refl, rfl, keep, rfl, code, addS acc 20⟩

/-- The opcode load and the count update use checked fetches and an
aligned readable opcode when given a permission map. -/
theorem incrementWithAccess {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64SigOps.size))
    (read : Need mode (fun a => DataAccess a.readable (sp + 12) 4))
    (hm : Mapped base coreRV64SigOps m)
    (keep : Held sp guard initial accurate r)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc))
    (code : readLE m (sp + 12) 4 = word op.toNat) :
    ArrivesWith mode ⟨base + 106, r, m⟩ (Added base sp guard initial accurate m op
      (acc + opcodeSigOps accurate prev op)) := by
  have one := keep.2.1
  have byte := extend_small (n := op.toNat) (by have := op.toNat_lt; omega)
  rv_block hm
  rw [keep.1, code, byte, one, (classify op).1, opcodeSigOps]
  refine ⟨read, ?_⟩
  by_cases single : isCheckSigOpcode op = true
  · rw [ite_eq_left single, ite_eq_left single]
    rv_block hm
    rw [count]
    exact ⟨_, .refl, rfl, keep, rfl, rfl, addS acc 1⟩
  rw [ite_eq_right single, ite_eq_right single]
  rv_block hm
  rw [one, (classify op).2.1]
  by_cases many : isCheckMultiSigOpcode op = true
  · rw [ite_eq_left many, ite_eq_left many, maxPubKeysPerMultiSig]
    exact multi ex hm keep old count rfl
  rw [ite_eq_right many, ite_eq_right many]
  exact ⟨_, .refl, rfl, keep, rfl, rfl, count⟩

/-- From the success edge of the reader, the linked RV64 code loads
the opcode and adds its contribution to the low word of the count. -/
theorem increment (hm : Mapped base coreRV64SigOps m)
    (keep : Held sp guard initial accurate r)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc))
    (code : readLE m (sp + 12) 4 = word op.toNat) :
    Arrives ⟨base + 106, r, m⟩ (Added base sp guard initial accurate m op
      (acc + opcodeSigOps accurate prev op)) :=
  incrementWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    hm keep old count code

end BtcLean.Impl.ISA.RV64.SigOps
