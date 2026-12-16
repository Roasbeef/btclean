import BtcLean.Impl.ISA.X86.EvalLegacyAllSetup

/-!
  # The x86-64 ordinary signing words before the writer call

  Checked claims:
  * The base type minus two and the ANYONECANPAY mask use the actual method.
  * The fresh receiver occupies exactly thirteen words.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The saved base type minus two, at the actual 32-bit width. -/
def modeWord (method : UInt8) : Word :=
  resize false (baseType method - 2)

/-- The upper bit controls whether there is one input. -/
def payMask (method : UInt8) : Word :=
  if Script.Sighash.anyoneCanPay method.toUInt32 then 128 else 0

/-- The 32-bit operation on the method isolates exactly the high
bit of the original byte. -/
theorem payMask_eq (method : UInt8) :
    resize false (method.toBitVec.zeroExtend 64 &&& 128) = payMask method := by
  simp only [payMask, Script.Sighash.anyoneCanPay, resize, Bool.false_eq_true,
    ↓reduceIte, bne_iff_ne]
  split_ifs <;> bv_decide

/-- The local word distinguishes NONE, SINGLE and the ordinary output case. -/
def modeLocal (m : Memory) (sp : Word) (method : UInt8) : Memory :=
  storeLE 4 m (sp + 40) (modeWord method)

/-- The ordinary writer setup subtracts two from the base type,
saves the result and clears its thirteen-word receiver. -/
theorem modeSetup {method : UInt8} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (df : (r dfSlot).getLsbD 0 = false)
    (read : UserSpan p.readable sp 792) (write : UserSpan p.writable sp 792)
    (kind : resize false (readLE m (sp + 68) 4) = baseType method)
    (full : resize false (readLE m (sp + 44) 4) = method.toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨base + 171, r, f, m, fs⟩ (fun t =>
      t.pc = base + 218 ∧ t.fsBase = fs ∧
      t.mem = repeatWord (modeLocal m sp method) (sp + 624) 13 0 ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = sp + 624 ∧ t.regs 5 = payMask method ∧ t.directionFlag = false) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot write (by decide), ?_⟩
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at kind full
  rw [kind, full]
  have stored : Mapped base coreAMD64SignatureHash (modeLocal m sp method) :=
    Eval.mapStore code ex (Spend.xSlot write (by decide))
  x86_block stored
  have ctx : UserSpan p.writable (sp + 624) 104 := Spend.xSlot write (by decide)
  refine ⟨ctx, ?_⟩
  split_ifs with failed
  · exact ⟨(ex.2 218 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      top, rfl, rfl, rfl, rfl, payMask_eq method, df⟩
  exact (failed ⟨df, ctx.1⟩).elim

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
