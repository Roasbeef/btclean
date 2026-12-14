import BtcLean.Impl.ISA.X86.EvalCheckSigLoop

/-!
  # The x86-64 call that appends the signature

  The base-version arm prepares a second inline CScript after the
  25-byte scriptCode. Its first argument is the blank local object
  and its second is the original unlocking signature vector.

  Checked claims:
  * The 32-byte object is cleared by both aligned stores.
  * The real call pushes EvalChecksig +539 below the frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

/-- The cleared CScript occupies the 32-byte interval at +80. -/
def blank (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 8 (storeLE 8 m (sp + 80) 0) (sp + 88) 0
  storeLE 8 (storeLE 8 a (sp + 96) 0) (sp + 104) 0

/-- The new frame contains the actual return link below the local object. -/
def atBuilder (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (blank m sp) (sp - 8) (coreAMD64EvalCheckSigBase + 539)

/-- Version zero calls the signature constructor with the empty
local object and the original signature vector as its arguments. -/
theorem callBuilder (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp) (write : UserSpan p.writable sp 184)
    (link : UserSpan p.writable (sp - 8) 8) (legacy : r 3 = 0)
    (low : (sp + 80).toNat % 16 = 0) (high : (sp + 96).toNat % 16 = 0) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 504, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64BuildSignatureScriptBase ∧ t.fsBase = fs ∧ t.mem = atBuilder m sp ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 3 = 0 ∧
      t.regs 7 = sp + 80 ∧ t.regs 6 = r 5) := by
  have safe := Payload.textAway write ex
  x86_block code
  rw [legacy, ite_eq_right (by decide)]
  x86_block code
  simp only [zeroAdd, rsp, low, true_and]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := (code.afterStore 8 0 (safe.storeField 80 8 (by decide))).afterStore 8 0
    (safe.storeField 88 8 (by decide))
  x86_block a
  simp only [zeroAdd, rsp, high, true_and]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 96 8 (by decide))).afterStore 8 0
    (safe.storeField 104 8 (by decide))
  x86_block b
  simp only [rsp]
  exact ⟨link, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, legacy, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
