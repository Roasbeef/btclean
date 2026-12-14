import BtcLean.Impl.ISA.X86.GetOp
import BtcLean.Impl.ISA.Core.Count

/-!
  # The x86-64 signature opcode increment

  A successful call to GetScriptOp leaves a four-byte opcode at
  the caller's stack pointer plus 12. The low word of the count
  accumulates the cost of this opcode before the loop tests the
  updated iterator.

  Checked claims:
  * For every current and previous opcode and both accuracy modes,
    the linked branches add exactly opcodeSigOps modulo 2^32.
  * These blocks retain the current opcode and all loop parameters.
  * With a map the linked load and each branch target are checked.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {base sp fs : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The counter retains the output pointer, script reference, low
accuracy byte and the caller's R15 across the reader call. -/
def Held (sp : Word) (initial : Nat → Word) (accurate : Bool) (r : Nat → Word) : Prop :=
  r 4 = sp ∧ r 12 = sp + 12 ∧ (r 13).truncate 8 = (if accurate then 1 else 0) ∧
    r 14 = initial 7 ∧ r 15 = initial 15

/-- The update leaves the current opcode in EAX for the next iteration. -/
def Added (base sp fs : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (op : UInt8) (total : Nat) (t : State) : Prop :=
  t.pc = base + 133 ∧ Held sp initial accurate t.regs ∧ t.mem = m ∧ t.fsBase = fs ∧
    t.regs 0 = word op.toNat ∧ t.regs 3 = zx (word total)

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem atUpdate {mode : Option Permissions} {pc : Word} {f : Flags}
    {post : State → Prop}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size))
    (pcEq : pc = base + 133) (done : post ⟨pc, r, f, m, fs⟩) :
    ArrivesWith mode ⟨pc, r, f, m, fs⟩ post := by
  subst pc
  exact ArrivesWith.refl (fun a h => ((ex a h).2 133 (by decide +kernel)).1) done

private theorem multi {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size))
    (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc)) (code : r 0 = word op.toNat) :
    ArrivesWith mode ⟨base + 208, r, f, m, fs⟩ (Added base sp fs initial accurate m op
      (acc + if accurate ∧ 81 ≤ prev.toNat ∧ prev.toNat ≤ 96 then prev.toNat - 80 else 20)) := by
  x86_block hm
  simp only [zeroAdd, old]
  have test := (classify prev).2.2.2.2.2
  unfold belowEq zx at test
  rw [test]
  by_cases smallOp : 81 ≤ prev.toNat ∧ prev.toNat ≤ 96
  · have ok : small prev = true := decide_eq_true smallOp
    rw [ok, ite_eq_right (by decide : (!true) ≠ true)]
    x86_block hm
    rw [keep.2.2.1]
    cases accurate with
    | true =>
      rw [ite_eq_left (by decide),
        ite_eq_left (show true = true ∧ 81 ≤ prev.toNat ∧ prev.toNat ≤ 96 from ⟨rfl, smallOp⟩)]
      x86_block hm
      simp only [zeroAdd, old, count]
      exact atUpdate ex rfl ⟨rfl, keep, rfl, rfl, code, (precise prev acc ok).2⟩
    | false =>
      rw [ite_eq_right (by decide)]
      x86_block hm
      rw [count]
      exact atUpdate ex rfl ⟨rfl, keep, rfl, rfl, code, addZ acc 20⟩
  have bad : small prev = false := decide_eq_false smallOp
  rw [bad, ite_eq_left (by decide : (!false) = true), ite_eq_right (fun h => smallOp h.2)]
  x86_block hm
  rw [count]
  exact atUpdate ex rfl ⟨rfl, keep, rfl, rfl, code, addZ acc 20⟩

/-- With a supplied map the counter checks the opcode load and adds
its exact contribution modulo 2^32 in either accuracy mode. -/
theorem incrementWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size))
    (read : Need mode (fun a => UserSpan a.readable (sp + 12) 4))
    (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (code : readLE m (sp + 12) 4 = word op.toNat) :
    ArrivesWith mode ⟨base + 107, r, f, m, fs⟩ (Added base sp fs initial accurate m op
      (acc + opcodeSigOps accurate prev op)) := by
  have byte := GetOp.low (n := op.toNat) (by have := op.toNat_lt; omega)
  x86_block hm
  simp only [zeroAdd, keep.1, code, byte]
  refine ⟨read, ?_⟩
  have test := (classify op).2.2.2.1
  unfold belowEq zx at test
  rw [test, opcodeSigOps]
  by_cases single : isCheckSigOpcode op = true
  · rw [ite_eq_left single, ite_eq_left single]
    x86_block hm
    rw [count]
    exact atUpdate ex rfl ⟨rfl, keep, rfl, rfl, rfl, addZ acc 1⟩
  rw [ite_eq_right single, ite_eq_right single]
  x86_block hm
  simp only [zeroAdd]
  have test := (classify op).2.2.2.2.1
  unfold belowEq zx at test
  rw [test]
  by_cases many : isCheckMultiSigOpcode op = true
  · rw [ite_eq_left many, ite_eq_left many, maxPubKeysPerMultiSig]
    exact multi ex _ hm keep old count rfl
  rw [ite_eq_right many, ite_eq_right many]
  exact atUpdate ex rfl ⟨rfl, keep, rfl, rfl, rfl, count⟩

/-- From the reader success edge, the linked x86-64 code loads the
opcode and adds its contribution to the low word of the count. -/
theorem increment (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (code : readLE m (sp + 12) 4 = word op.toNat) :
    Arrives ⟨base + 107, r, f, m, fs⟩ (Added base sp fs initial accurate m op
      (acc + opcodeSigOps accurate prev op)) :=
  incrementWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    f hm keep old count code

end BtcLean.Impl.ISA.X86.SigOps
