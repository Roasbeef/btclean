import BtcLean.Impl.ISA.X86.EngineWitnessSigningSplit

/-!
  # The measured output length for each legacy mode

  Checked claims:
  * The two checked edits preserve the neighboring words and both
    arrays. Every other mode reaches the input-slice decision directly.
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

/-- NONE enters its sequence loop, SINGLE its output loop,
and all other modes the ANYONECANPAY test. -/
def SigningChoice (body : TxBody) (method : UInt8) (x : State) : Prop :=
  if isNone method.toUInt32 then
    x.pc = btcdAMD64CalcSignatureHashBase + 897 ∧ x.regs 0 = 0 ∧
      x.regs 1 = word body.inputs.val.length
  else if isSingle method.toUInt32 then
    x.pc = btcdAMD64CalcSignatureHashBase + 736 ∧ x.regs 0 = 0
  else x.pc = btcdAMD64CalcSignatureHashBase + 521

private theorem savedCount (loop : SigningCursor body i ptr code.length z
    body.inputs.val.length w) (selected : x.regs 10 = word i)
    (caller : x.regs 4 = signingSP + 8 ∧ x.regs 5 = signingSP + 240 ∧ x.regs 14 = 0x6000 ∧
    x.fsBase = z.fsBase ∧ x.regs 46 = 0 ∧ x.regs 47 = 0)
    (mem : x.mem = storeLE 8 w.mem (signingSP + 112)
      (word (TxCopy.outputCount i body.outputs.val.length method.toUInt32))) :
    SigningWork body i method ptr code.length z 0 0 x := by
  refine ⟨caller, selected, ?_, ?_, ?_⟩
  · rw [mem]
    exact loop.fields.limit
  · rw [mem]
    exact loop.data.stack (dest := signingSP + 112) (n := 8)
      (fun _ _ gap => gap.read_store ..) (by decide)
  rw [mem]
  exact loop.frame.trans signingLimit_frame

/-- The original output limit and the checked nonexceptional branch
suffice to reach every mode's next test with its measured output count. -/
theorem SigningCursor.mode (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (pc : x.pc = btcdAMD64CalcSignatureHashBase + 443) (regs : x.regs = w.regs)
    (seg : x.fsBase = w.fsBase) (mem : x.mem = w.mem) :
    ∃ y, CheckedTrace permissions x y ∧ SigningWork body i method ptr code.length z 0 0 y ∧
      SigningChoice body method y := by
  obtain ⟨u, path, loc, top, saved, thread, tls, low, high, selected, same⟩ :=
    loop.split entry start copied pc regs seg mem
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans loop.frame.kept)
  rw [← same] at image
  unfold signingTarget at loc
  by_cases none : isNone method.toUInt32
  · rw [ite_eq_left none] at loc
    obtain ⟨_, y, run, pos, sp, bp, g, fs, l, h, idx, zero, count, out⟩ :=
      signingNone (f := u.flags) (fs := u.fsBase) image ex (readable (by decide))
        (writable (by decide) (by decide)) top
    rw [← loc] at run
    refine ⟨y, path.trans run, savedCount loop (idx.trans selected)
      ⟨sp.trans top, bp.trans saved, g.trans thread, fs.trans tls,
        l.trans low, h.trans high⟩ ?_, ?_⟩
    · rw [out, same, TxCopy.outputCount, ite_eq_left none]
      rfl
    rw [SigningChoice, ite_eq_left none]
    rw [same] at count
    exact ⟨pos, zero, count.trans loop.fields.length⟩
  rw [ite_eq_right none] at loc
  by_cases single : isSingle method.toUInt32
  · rw [ite_eq_left single] at loc
    have bound : i < body.outputs.val.length := lt_of_not_ge (fun h => regular ⟨single, h⟩)
    have room : readLE u.mem (signingSP + 120) 8 = word body.outputs.val.length := by
      rw [same]
      exact loop.fields.room
    have inc : u.regs 10 + 1 = word (i + 1) := by
      rw [selected, word, word, BitVec.ofNat_add]
      rfl
    have small := entry.tx.limits.outputs
    obtain ⟨_, y, run, pos, sp, bp, g, fs, l, h, idx, zero, out⟩ :=
      signingLimit (f := u.flags) (fs := u.fsBase) image ex (readable (by decide))
        (writable (by decide) (by decide)) top
        (by rw [room, inc]; simp only [word, BitVec.toNat_ofNat]; omega)
    rw [← loc] at run
    refine ⟨y, path.trans run, savedCount loop (idx.trans selected)
      ⟨sp.trans top, bp.trans saved, g.trans thread, fs.trans tls,
        l.trans low, h.trans high⟩ ?_, ?_⟩
    · rw [out, same, inc, TxCopy.outputCount, ite_eq_right none, ite_eq_left single]
    rw [SigningChoice, ite_eq_right none, ite_eq_left single]
    exact ⟨pos, zero⟩
  rw [ite_eq_right single] at loc
  refine ⟨u, path, ⟨⟨top, saved, thread, tls, low, high⟩, selected, ?_,
    same.symm ▸ loop.data, same.symm ▸ loop.frame⟩, ?_⟩
  · rw [same, TxCopy.outputCount, ite_eq_right none, ite_eq_right single]
    exact loop.fields
  rwa [SigningChoice, ite_eq_right none, ite_eq_right single]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
