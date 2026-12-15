import BtcLean.Impl.ISA.X86.ExecutePatternBytes

/-!
  # Rejoining the three pushEncoding writers

  Checked claims:
  * The actual return link and saved words determine the exact
    number of header bytes and their values at the common append.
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

/-- Every admissible length reaches the common append instruction
with the selected width and the exact header memory. -/
theorem patternHeader {bytes : List UInt8}
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable ptr (Spend.signatureHeader bytes).length)
    (read : UserSpan p.readable sp 120)
    (away : DisjointRead ptr (Spend.signatureHeader bytes).length sp 120)
    (top : s.regs 4 = sp + 8) (result : s.regs 0 = ptr)
    (pc : s.pc = patternLink bytes.length)
    (len : readLE s.mem (sp + 112) 8 = word bytes.length)
    (cap : readLE s.mem (sp + 56) 8 = word (Script.pushEncoding bytes).length)
    (limit : bytes.length ≤ 520) :
    ∃ t, CheckedTrace p s t ∧
      HeaderAt s.regs s.fsBase sp ptr (word bytes.length) (word (Script.pushEncoding bytes).length)
        (word (Spend.signatureHeader bytes).length) (patternBytes s.mem ptr bytes.length) t := by
  rw [Spend.signatureHeader_length limit] at write away ⊢
  rw [patternLink] at pc
  rw [patternBytes]
  split_ifs at write away pc ⊢
  · obtain ⟨_, t, trace, done⟩ := patternShort (f := s.flags) (fs := s.fsBase)
      mapped ex write read away top result
    rw [← pc] at trace
    rw [len, cap] at done
    exact ⟨t, trace, done⟩
  · obtain ⟨_, t, trace, done⟩ := patternMedium (f := s.flags) (fs := s.fsBase)
      mapped ex write read away top result
    rw [← pc] at trace
    rw [len, cap] at done
    exact ⟨t, trace, done⟩
  obtain ⟨_, t, trace, done⟩ := patternWide (f := s.flags) (fs := s.fsBase)
    mapped ex write read away top result
  rw [← pc] at trace
  rw [len, cap] at done
  exact ⟨t, trace, done⟩

end BtcLean.Impl.ISA.X86.Execute
