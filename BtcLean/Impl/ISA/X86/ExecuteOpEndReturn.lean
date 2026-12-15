import BtcLean.Impl.ISA.X86.ExecuteOpEndRead

/-!
  # The x86-64 one-byte and end-of-script returns

  Checked claims:
  * The linked epilogues return the next index or minus one while
    restoring the original frame and unwinding the pushed link.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

/-- The checked return supplies AX from the corresponding branch. -/
def OpEndBack (m : Memory) (r : Nat → Word) (fs value : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4 + 8) 8 ∧ t.regs 4 = r 4 + 16 ∧ t.regs 5 = readLE m (r 4) 8 ∧
    t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
    t.mem = m ∧ t.regs 0 = value

/-- The exhausted cursor returns minus one without any opcode read. -/
theorem opEndStop (mapped : Mapped btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd m)
    (ex : UserSpan p.executable btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd.size)
    (read : UserSpan p.readable (r 4) 16)
    (ret : (readLE m (r 4 + 8) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64ScriptOpEndBase + 283, r, f, m, fs⟩
      (OpEndBack m r fs (-1)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ScriptOpEndBase
        btcdAMD64ScriptOpEnd.size) := Need.some.mpr ex
  x86_block mapped
  exact ⟨by simpa using read.field 0 8 (by decide), Spend.xSlot read (by decide),
    ret, by repeat' constructor⟩

/-- A non-push opcode returns the one-byte successor computed in DX. -/
theorem opEndSingle (mapped : Mapped btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd m)
    (ex : UserSpan p.executable btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd.size)
    (read : UserSpan p.readable (r 4) 16)
    (ret : (readLE m (r 4 + 8) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64ScriptOpEndBase + 278, r, f, m, fs⟩
      (OpEndBack m r fs (r 2)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ScriptOpEndBase
        btcdAMD64ScriptOpEnd.size) := Need.some.mpr ex
  x86_block mapped
  exact ⟨by simpa using read.field 0 8 (by decide), Spend.xSlot read (by decide),
    ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
