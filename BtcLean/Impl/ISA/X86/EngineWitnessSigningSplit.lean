import BtcLean.Impl.ISA.X86.EngineWitnessSigningWork

/-!
  # The mode selected by the received method

  Checked claims:
  * The actual low-five-bit spill determines which output edit runs.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

open BtcLean.Script.Sighash

variable {w : State}

/-- The saved mode word distinguishes NONE, SINGLE and all remaining methods. -/
def signingTarget (method : UInt8) : Word :=
  if isNone method.toUInt32 then 458 else if isSingle method.toUInt32 then 485 else 521

/-- Testing the low five bits preserves the interpretation of both defined
shortening modes, regardless of the original method's three high bits. -/
theorem signingTarget_eq (method : UInt8) :
    let mode := resize false (signingMode (method.toBitVec.zeroExtend 64))
    (if mode = 2 then (458 : Word) else if mode = 3 then 485 else 521) =
      signingTarget method := by
  have none : (resize false (signingMode (method.toBitVec.zeroExtend 64)) == 2) =
      isNone method.toUInt32 := by
    simp only [isNone, baseType, signingMode, resize]
    bv_decide
  simp only [signingTarget, ← none, ← signingSingle, beq_iff_eq]

/-- The full input cursor and preserved four-byte mode reach the
corresponding linked branch without modifying memory or the selected register. -/
theorem SigningCursor.split (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w)
    (pc : x.pc = btcdAMD64CalcSignatureHashBase + 443) (regs : x.regs = w.regs)
    (seg : x.fsBase = w.fsBase) (mem : x.mem = w.mem) :
    ∃ y, CheckedTrace permissions x y ∧ y.pc = btcdAMD64CalcSignatureHashBase +
      signingTarget method ∧
      y.regs 4 = signingSP + 8 ∧ y.regs 5 = signingSP + 240 ∧ y.regs 14 = 0x6000 ∧
      y.fsBase = z.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0 ∧
      y.regs 10 = word i ∧ y.mem = w.mem := by
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans loop.frame.kept)
  have low := (loop.frame.slots copied.slots).1
  have kind : resize false (resize false (readLE w.mem (signingSP + 52) 4)) =
      resize false (signingMode (method.toBitVec.zeroExtend 64)) := by
    simp only [resize, Bool.false_eq_true, ↓reduceIte, low]
    bv_decide
  obtain ⟨top, saved, thread, tls, low, high⟩ := loop.caller
  obtain ⟨_, y, run, loc, sp, bp, g, fs, l, h, selected, same⟩ :=
    signingSplit (f := x.flags) (fs := w.fsBase) image ex (readable (by decide)) top kind
  rw [← pc, ← regs, ← seg, ← mem] at run
  exact ⟨y, run, loc.trans (congrArg _ (signingTarget_eq method)),
    sp.trans top, bp.trans saved, g.trans thread, fs.trans tls, l.trans low,
    h.trans high, selected.trans loop.selected, same⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
