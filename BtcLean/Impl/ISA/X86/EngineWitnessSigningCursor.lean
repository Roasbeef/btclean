import BtcLean.Impl.ISA.X86.EngineWitnessSigningData

/-!
  # The first signing-loop test

  Checked claims:
  * The new input table, original script words, selected index and
    both unedited arrays reach the actual zero-cursor test.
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

variable {w : State}

/-- The cursor counts the copied inputs that have received their
signing scripts. Sequence and output edits have yet to start. -/
structure SigningCursor (body : TxBody) (i : Nat) (ptr : Word) (len : Nat)
    (z : State) (n : Nat) (w : State) : Prop where
  /-- The next instruction checks the cursor. -/
  pc : w.pc = btcdAMD64CalcSignatureHashBase + 300
  /-- The stack registers, thread and zero vector are intact. -/
  caller : w.regs 4 = signingSP + 8 ∧ w.regs 5 = signingSP + 240 ∧ w.regs 14 = 0x6000 ∧
    w.fsBase = z.fsBase ∧ w.regs 46 = 0 ∧ w.regs 47 = 0
  /-- AX advances through the original input count in DX. -/
  cursor : w.regs 0 = word n
  /-- DX was loaded from the copied input header. -/
  count : w.regs 2 = word body.inputs.val.length
  /-- The program and capacity were reloaded from three saved fields. -/
  script : w.regs 6 = word len ∧ w.regs 8 = ptr ∧ w.regs 9 = 25
  /-- The chosen input is the one saved by the signing method. -/
  selected : w.regs 10 = word i
  /-- The full-count test is the last reached loop header. -/
  bound : n ≤ body.inputs.val.length
  /-- Both table headers and the end fields retain their original values. -/
  fields : SigningOriginal body w.mem (signingSP + 72)
  /-- Both copied vectors preserve every field outside the completed edits. -/
  data : SigningData body i ptr len n 0 0 w.mem
  /-- All saved caller slots and all original objects survive. -/
  frame : SigningFrame z.mem w.mem

/-- The return, temporary and working copies, and five linked reloads
supply the input script pass from the original selected transaction. -/
theorem CloneReturn.cursor (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (ret : CloneReturn body y z)
    (copied : CloneCopied body i method ptr code a b z) :
    ∃ w, CheckedTrace permissions z w ∧ SigningCursor body i ptr code.length z 0 w := by
  obtain ⟨u, path, pc, mem, top, bp, gor, fs, lo, hi⟩ := ret.prepare entry start copied
  have held : SigningFrame z.mem u.mem := by rw [mem]; exact signingWorking_kept _
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans held.kept)
  obtain ⟨_, w, step, loc, sp, base, thread, seg, low, high, ax, dx, si, r8, r9, r10, same⟩ :=
    signingCursor (f := u.flags) (fs := u.fsBase) image ex (readable (by decide)) top
  rw [← pc] at step
  have fields : SigningOriginal body u.mem (signingSP + 72) := by
    rw [mem]
    exact ret.localBody.copy
  obtain ⟨_, cap, len, addr, _, _, _, _, index⟩ := held.slots copied.slots
  refine ⟨w, path.trans step, loc, ⟨sp.trans top, base.trans bp, thread.trans gor,
    seg.trans fs, low.trans lo, high.trans hi⟩, ax, dx.trans fields.length,
    ⟨si.trans len, r8.trans addr, r9.trans cap⟩, r10.trans index, Nat.zero_le _,
    same.symm ▸ fields, ?_, same.symm ▸ held⟩
  rw [same, mem]
  exact copied.working entry

/-- The full count enters the mode selection without accessing
the word beyond the end of the copied input table. -/
theorem SigningCursor.exit (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w) :
    ∃ x, CheckedTrace permissions w x ∧ x.pc = btcdAMD64CalcSignatureHashBase + 443 ∧
      x.regs = w.regs ∧ x.fsBase = w.fsBase ∧ x.mem = w.mem := by
  have img := entry.signing.after ((start.kept copied.kept).trans loop.frame.kept)
  obtain ⟨_, x, step, loc, regs, fs, mem⟩ :=
    signingDone (f := w.flags) (fs := w.fsBase) (r := w.regs)
      img.1 img.2.1 (loop.cursor.trans loop.count.symm)
  rw [← loop.pc] at step
  exact ⟨x, step, loc, regs, fs, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
