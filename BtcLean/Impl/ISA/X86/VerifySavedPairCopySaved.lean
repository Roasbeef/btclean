import BtcLean.Impl.ISA.X86.VerifySavedPairCopyFrame

/-!
  # The masked call saves both adjacent script objects

  The helper places the 25 locking bytes at offset 48. The
  signature builder takes the empty object at offset 80.
  The later return uses the registers and guard above both.

  Checked claims:
  * The two scripts are inline and their sizes are 25 and zero.
  * The six original saves, checker, version and guard are exact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

/-- Earlier fields outside the script copy, new object and return
link keep the contents installed by EvalChecksig. -/
theorem CopyPath.kept (path : CopyPath s t) {a : Word} {n : Nat}
    (args : DisjointRead (helperSP - 8) 8 a n)
    (target : DisjointRead (helperSP + 80) 32 a n)
    (source : DisjointRead (helperSP + 48) 25 a n) :
    readLE t.mem a n = readLE
      (localScript s.mem helperSP 0x4800 (readLE s.mem (0x6000 + 40) 8) s.regs) a n := by
  obtain ⟨_, _, mem, _, entry⟩ := path.via
  obtain ⟨_, copied, _, store⟩ := entry.stores
  rw [store, builderRead _ args target, copied _ _ source, mem]

/-- The signature builder receives an empty inline CScript. -/
theorem CopyPath.blank (path : CopyPath s t) :
    Core.Storage t.mem (t.regs 7) (t.regs 7) 0 := by
  obtain ⟨_, _, _, _, entry⟩ := path.via
  obtain ⟨_, _, _, store⟩ := entry.stores
  have last : readLE t.mem (helperSP + 104) 8 = 0 := by
    rw [store, atBuilder, DisjointRead.read_store
      (separate (by decide) (by decide) (by decide)), Eval.CheckSig.blank, Scan.read_eight]
  refine .inl ⟨?_, by decide, rfl⟩
  rw [path.args.1, ← Next.readFour]
  exact congrArg (BitVec.zeroExtend 64)
    (Eval.Hash.readHalves.2.trans (congrArg (fun v : Word => (v >>> 32).truncate 32) last))

/-- The measured scriptCode object stays in direct mode with size 25. -/
theorem CopyPath.inlineSize (path : CopyPath s t) :
    Core.Storage t.mem (helperSP + 48) (helperSP + 48) 25 := by
  refine .inl ⟨?_, by decide, rfl⟩
  change readLE t.mem (helperSP + 76) 4 = word 25
  rw [path.kept, localScript, inlineMemory, ← Next.readFour, Btcd.RiscV.readLE_store32]
  · rfl
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The inline scriptCode is exactly the locking program that supplied
the original interpreter's RDX and RCX. -/
theorem CopyPath.inlineView (path : CopyPath s t)
    (src : Core.ScriptRange s.mem data (data + 25) (Script.payToPubKeyHashScript hash))
    (size : hash.length = 20) :
    Core.ScriptRange t.mem (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash) := by
  have n := Spend.keyHashLength size
  refine ⟨by rw [n]; decide, src.bound, fun i hi => ?_⟩
  have fit : i < 25 := n ▸ hi
  obtain ⟨_, _, mem, _, entered⟩ := path.via
  rw [entered.bytes i fit, mem]
  have apart : DisjointRead helperSP 184 data 25 :=
    separate (by decide) (by decide) (by decide)
  exact ((localFrame _ _ _ _ _).byte apart fit).trans (src.contents i hi)

/-- All six registers saved below the EvalChecksig link and the
guard in the last local slot agree with their original values. -/
theorem CopyPath.saved (path : CopyPath s t) :
    HelperSaved t.mem s.regs ∧
      readLE t.mem (helperSP + 120) 8 = readLE t.mem (0x6000 + 40) 8 := by
  rw [show readLE t.mem (0x6000 + 40) 8 = readLE s.mem (0x6000 + 40) 8 from
    path.frame _ _ (separate (by decide) (by decide) (by decide))]
  simp (disch := first | apply separate <;> decide | fail) only
    [HelperSaved, path.kept, localScript, inlineMemory, activated, prologue,
      DisjointRead.read_store, Scan.read_eight, true_and]

/-- The same checker pointer and version zero are available for the
later base-version checks. -/
theorem CopyPath.mode (path : CopyPath s t) :
    readLE t.mem helperSP 8 = 0x4800 ∧ readLE t.mem (helperSP + 44) 4 = 0 := by
  constructor
  · simp (disch := first | apply separate <;> decide | fail) only
      [path.kept, localScript, inlineMemory, activated, DisjointRead.read_store, Scan.read_eight]
  rw [← Next.readFour]
  simp (disch := first | apply separate <;> decide | fail) only
    [path.kept, localScript, inlineMemory, DisjointRead.read_store, Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
