import BtcLean.Impl.ISA.X86.ExecuteOpEndReturn

/-!
  # The direct twenty-byte push in x86-64 scriptOpEnd

  Checked claims:
  * The payload fits and the helper returns the offset 23
    without interpreting any of the hash bytes as opcodes.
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

/-- The direct push at byte two advances by the encoded length
after checking that it fits within the remaining 22 bytes. -/
theorem opEndPush (mapped : Mapped btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd m)
    (ex : UserSpan p.executable btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd.size)
    (read : UserSpan p.readable (r 4) 16)
    (ret : (readLE m (r 4 + 8) 8).toNat < 2 ^ 47)
    (len : r 3 = 25) (push : r 1 = 20) (start : r 2 = 3) :
    RunToRet (some p) ⟨btcdAMD64ScriptOpEndBase + 42, r, f, m, fs⟩
      (OpEndBack m r fs 23) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ScriptOpEndBase
        btcdAMD64ScriptOpEnd.size) := Need.some.mpr ex
  x86_block mapped
  rw [push, ite_eq_right (by decide)]
  x86_block mapped
  simp only [len, start, push]
  x86_block mapped 246
  x86_block mapped 263
  exact ⟨by simpa using read.field 0 8 (by decide), Spend.xSlot read (by decide),
    ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
