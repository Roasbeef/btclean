import BtcLean.Impl.ISA.RV64.EngineWitnessSigningLimit

/-!
  # The working transaction through the signing edits

  Checked claims:
  * Only the output length can change at mode selection.
  * The completed script vector and both copied arrays remain live
    on each branch, along with the original selected index.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script

variable {y z w x : State}

/-- The signing frame has determined the output length. Positions
separately count completed sequence and blank output edits. -/
structure SigningState (body : TxBody) (i : Nat) (method : UInt8) (ptr : Word) (len : Nat)
    (z : State) (sequences blanks : Nat) (b : State) : Prop where
  /-- The signing stack and goroutine are intact. -/
  caller : b.regs 2 = signingSP ∧ b.regs 27 = 0x6000
  /-- The register still carries the original selected index. -/
  selected : b.regs 9 = word i
  /-- The copied header has the output length determined by the method. -/
  header : SigningHeader body i method b.mem
  /-- The input scripts are complete, and the two remaining cursors are explicit. -/
  data : SigningData body i ptr len body.inputs.val.length sequences blanks b.mem
  /-- The copied script, outer arguments and original data are protected. -/
  frame : SigningFrame z.mem b.mem

/-- Every reached branch retains the caller and all scripts, with its
precise entry PC, measured length and both later edit cursors at zero. -/
theorem SigningCursor.mode (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w)
    (test : x.pc = btcdRV64CalcSignatureHashBase + 360)
    (regs : x.regs = w.regs) (mem : x.mem = w.mem)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    ∃ b, CheckedTrace permissions x b ∧ ModePoint body i method b ∧
      SigningState body i method ptr code.length z 0 0 b := by
  obtain ⟨b, path, point, caller, idx, store, len⟩ :=
    loop.adjust entry copied test regs mem regular
  exact ⟨b, path, point, caller, idx, loop.fields.choose regular store len,
    loop.data.lower store (by decide), loop.frame.trans (.length store)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
