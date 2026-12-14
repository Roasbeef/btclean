import BtcLean.Impl.ISA.X86.ExecuteVerifierBuffer

/-!
  # The x86-64 result buffer after both linked clears

  Checked claims:
  * The measured parser branch determines the starting register.
    Either checked path clears exactly the same 112-byte result.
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


/-- Selecting the returned record and clearing it leaves a full zero
buffer, with both successful and rejected continuations identified. -/
theorem prepareResult (ok : Bool)
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64ParseBaseSigVerifierBase + (if ok then 252 else 423))
    (top : s.regs 4 = sp + 8) (write : UserSpan p.writable (sp + 80) 112)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64ParseBaseSigVerifierBase + (if ok then 291 else 462) ∧
      t.regs = put s.regs (if ok then 9 else 2) (sp + 80) ∧ t.fsBase = s.fsBase ∧
      t.mem = storeLE 112 s.mem (sp + 80) 0 := by
  obtain ⟨_, u, path, atSite, regs, mem, tls⟩ :=
    pointResult (f := s.flags) (fs := s.fsBase) ok code ex top
  rw [← pc] at path
  let off : Nat := if ok then 257 else 428
  have mapped := region_mapped code off 34
  rw [← resultCode ok, ← mem] at mapped
  have fit : off + 34 ≤ btcdAMD64ParseBaseSigVerifier.size := by
    cases ok <;> decide +kernel
  have low : u.regs 46 = 0 := by rw [regs]; cases ok <;> exact lo
  have high : u.regs 47 = 0 := by rw [regs]; cases ok <;> exact hi
  obtain ⟨_, t, rest, done, same, seg, blank⟩ :=
    blankResult (r := u.regs) (f := u.flags) (fs := u.fsBase) ok mapped
      (ex.field off 34 fit) (by cases ok <;> decide) write
      (by rw [regs]; cases ok <;> rfl) low high
  rw [show btcdAMD64ParseBaseSigVerifierBase + word off + 0 =
    btcdAMD64ParseBaseSigVerifierBase + word off from BitVec.add_zero _, ← atSite] at rest
  refine ⟨t, (show CheckedTrace p s u from path).trans rest, ?_, same.trans regs, seg.trans tls, ?_⟩
  · rw [done]; cases ok <;> rfl
  rw [blank, mem]

end BtcLean.Impl.ISA.X86.Execute
