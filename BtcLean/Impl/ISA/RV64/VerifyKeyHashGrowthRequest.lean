import BtcLean.Impl.ISA.RV64.VerifyKeyHashCapacityReach

/-!
  # The RV64 signature growth request

  The builder computes capacity in a 32-bit register and passes it to
  the routine that changes the storage of the second CScript.

  Checked claims:
  * Every large signature requests its length with the header plus half.
  * The call keeps both width registers and the entire signature interval.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable {total : Nat}

/-- The low-word shift divides the full represented size by two
and the following low-word addition gives the exact capacity. -/
theorem growWord (bound : total ≤ 523) :
    (((((word total).truncate 32) >>> 1).signExtend 64 + word total).truncate 32).signExtend 64 =
      word (Spend.signatureCapacity total) := by
  have half : (word total).truncate 32 >>> 1 = (word (total / 2)).truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, word, BitVec.toNat_ofNat, BitVec.truncate,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    omega
  rw [half, Tokenizer.extend_small (by omega), BitVec.add_comm, ← Spend.signatureHalf bound,
    Spend.signatureCapacity_word bound, Tokenizer.extend_small (by
      unfold Spend.signatureCapacity
      omega)]

/-- The growth call retains both copies of the header width and
all the registers needed by the eventual payload copy. -/
def GrowthArgs (r : Nat → Word) (ptr : Word) (n width total : Nat) (t : State) : Prop :=
  t.pc = coreRV64PrevectorChangeBase ∧ t.regs 1 = coreRV64BuildSignatureScriptBase + 490 ∧
  t.regs 10 = pushObject ∧ t.regs 11 = word (Spend.signatureCapacity total) ∧
  t.regs 8 = word width ∧ t.regs 20 = word width ∧ PayloadRegs r ptr n t.regs

/-- The observed size goes through the actual 32-bit shift and add
before the linked capacity routine is called on the push object. -/
theorem growRequest
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : PayloadRegs r ptr n q) (cursor : q 8 = word width)
    (old : q 20 = word width) (count : q 15 = word total) (bound : total ≤ 523) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 474, q, m⟩ (fun t =>
      GrowthArgs r ptr n width total t ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count, growWord bound]
  refine ⟨_, .refl, ⟨rfl, rfl, regs.1.2.1, rfl, cursor, old, regs.after ?_⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All signatures longer than 27 bytes enter growth with their own
measured size and the unchanged header in memory. -/
theorem AtCapacity.grow (h : AtCapacity signature ptr b u v)
    (head : AtHeader script signature array b y u)
    (size : script.length ≤ 10000) (long : 27 < signature.length)
    (bound : signature.length ≤ 520) :
    CheckedArrives permissions v (fun s =>
      GrowthArgs b.regs ptr signature.length (Spend.signatureHeader signature).length
        (Script.pushEncoding signature).length s ∧ s.mem = v.mem) := by
  have pc := h.branch bound
  rw [ite_eq_right (by omega)] at pc
  have run := growRequest
    ((head.image.trace h.trace).mapped size (imageIndex coreRV64BuildSignatureScriptBase)
      rfl (by decide +kernel))
    (executable .buildSignature (by decide +kernel)) h.regs h.args.1 h.args.2.2.2
    h.args.2.2.1 (Spend.signatureTotal bound)
  rw [← pc] at run
  exact run

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
