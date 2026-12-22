import BtcLean.Impl.ISA.X86.EngineWitnessSigStore

/-!
  # The x86-64 CHECKSIG publication and return

  Checked claims:
  * The stack holds one active Boolean slice.
  * The handler restores the frame pointer and returns through
    the saved +2543 link with both error words zero.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


/-- The handler passes a nil error interface and leaves the given Boolean on the stack. -/
def SigStoredAt (s e f : State) (addr width : Word) : Prop :=
  Returns permissions e (· = f) ∧ f.pc = btcdAMD64DispatchOpcodeBase + 2543 ∧
  f.regs 4 = child old + (-64) ∧ f.regs 5 = s.regs 5 ∧
  f.regs 14 = 0x6000 ∧ f.fsBase = s.fsBase ∧ f.regs 46 = 0 ∧ f.regs 47 = 0 ∧
  f.regs 0 = 0 ∧ f.regs 3 = 0 ∧
  f.mem = StackPush.write e.mem (window 0) (window 2) 0 addr width width

variable {addr width : Word}

/-- The handler returns with a single active item, the chosen slice. -/
theorem SigStoredAt.fieldsWith {bits : Word} (stored : SigStoredAt s e f addr width)
    (orig : SigOrigin s e bits) :
    SliceAt f.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt f.mem (window 2) addr width width := by
  rw [stored.2.2.2.2.2.2.2.2.2.2]
  exact StackPush.fields (d := 0) (slots := 1003) orig.header
    (separate (by decide) (by decide) (by decide)) addr width width

/-- With clear flags the published slice occupies the first slot. -/
theorem SigStoredAt.fields (stored : SigStoredAt s e f addr width) (orig : SigOrigin s e) :
    SliceAt f.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt f.mem (window 2) addr width width :=
  stored.fieldsWith orig

/-- Every caller read outside the active depth, stack scratch and
array still agrees with the memory at CHECKSIG entry. -/
theorem SigStoredAt.higherWith {bits : Word} (stored : SigStoredAt s e f addr width)
    (orig : SigOrigin s e bits) :
    EqualKept s.mem f.mem := by
  have array : Allocated permissions (prior 2) old (window 2) 24 :=
    allocate (fun _ h => h) (by decide) (by decide)
  intro x n held gap depth
  rw [stored.2.2.2.2.2.2.2.2.2.2,
    StackPush.read (main := window 2) (d := 0) depth (array.apart held)]
  exact orig.higher _ _ held gap depth

/-- With clear flags the original caller fields survive the write. -/
theorem SigStoredAt.higher (stored : SigStoredAt s e f addr width) (orig : SigOrigin s e) :
    EqualKept s.mem f.mem :=
  stored.higherWith orig

/-- Both saved words survive the new header. The handler takes the
original checked return to the dispatcher's continuation. -/
theorem SigPlacedAt.exitWith {bits : Word} (placed : SigPlacedAt e t addr width)
    (saved : readLE e.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543)
    (orig : SigOrigin s e bits) (code : CheckSigCode s.mem) :
    ∃ f, SigStoredAt s e f addr width := by
  obtain ⟨start, pc, top, g, tls, lo, hi, effect⟩ := placed
  have hot := code.handler.after orig.higher.kept
  have bp : readLE t.mem (resultSP + 1048) 8 = s.regs 5 := by
    rw [effect, StackPush.read, orig.saved] <;> apply RV64.EngineWitness.separate <;> decide
  have link : readLE t.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
    rw [effect, StackPush.read, saved] <;> apply RV64.EngineWitness.separate <;> decide
  have ret := leaveCheckSig (r := t.regs) (f := t.flags) (fs := t.fsBase)
    (Eval.preserve start hot.1 hot.2.1) hot.2.1 (readable (by decide)) top bp link
  rw [← pc] at ret
  obtain ⟨last, f, finish, decoded, step, dest, sp, base, th, fs, l, h, same, nil⟩ := ret
  exact ⟨f, ⟨last, f, start.trans finish, decoded, step, rfl⟩, dest, sp, base, th.trans g,
    fs.trans (tls.trans orig.abi.1), l.trans lo, h.trans hi, nil.1, nil.2, same.trans effect⟩

/-- With clear flags the result reaches the dispatch continuation. -/
theorem SigPlacedAt.exit (placed : SigPlacedAt e t addr width)
    (saved : readLE e.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543)
    (orig : SigOrigin s e) (code : CheckSigCode s.mem) : ∃ f, SigStoredAt s e f addr width :=
  placed.exitWith saved orig code

/-- The original nil slice and a nil error interface are separate results. -/
def SigStored (s e f : State) : Prop := SigStoredAt s e f 0 0

/-- The handler returns with a single active item, the empty slice. -/
theorem SigStored.fields (stored : SigStored s e f) (orig : SigOrigin s e) :
    SliceAt f.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt f.mem (window 2) 0 0 0 :=
  SigStoredAt.fields (addr := 0) (width := 0) stored orig

/-- Every caller read outside the active depth, stack scratch and
array still agrees with the memory at CHECKSIG entry. -/
theorem SigStored.higher (stored : SigStored s e f) (orig : SigOrigin s e) :
    EqualKept s.mem f.mem :=
  SigStoredAt.higher (addr := 0) (width := 0) stored orig

/-- Both saved words survive the new header. The handler takes the
original checked return to the dispatcher's continuation. -/
theorem SigPlaced.leave (placed : SigPlaced e t) (skip : Skipped signature p e)
    (orig : SigOrigin s e) (code : CheckSigCode s.mem) : ∃ f, SigStored s e f :=
  SigPlacedAt.exit (addr := 0) (width := 0) placed skip.link orig code

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
