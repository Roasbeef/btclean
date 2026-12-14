import BtcLean.Impl.ISA.X86.ExecuteVerifierView

/-!
  # The x86-64 verifier record at its return instruction sequence

  Checked claims:
  * A successful parse writes the original arguments into the cleared
    buffer. A rejected parse leaves it entirely zero and keeps the error.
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


/-- Both checked branches produce the indicated buffer and reach their
own epilogue. Failure still has the original interface in RBX and RCX. -/
theorem makeResult (ok : Bool)
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64ParseBaseSigVerifierBase + (if ok then 252 else 423))
    (top : s.regs 4 = sp + 8) (write : UserSpan p.writable sp 192)
    (read : UserSpan p.readable sp 248)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64ParseBaseSigVerifierBase + (if ok then 413 else 462) ∧
      t.regs 4 = sp + 8 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.mem = recordResult s.mem sp s.regs ok ∧
      (ok = false → t.regs 3 = s.regs 3 ∧ t.regs 1 = s.regs 1) := by
  obtain ⟨u, run, done, regs, tls, blank⟩ :=
    prepareResult ok code ex pc top (write.field 80 112 (by decide)) lo hi
  cases ok
  · refine ⟨u, run, done, ?_⟩
    rw [regs]
    exact ⟨top, rfl, tls, lo, hi, blank, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨t, rest, atRet, seg, mem, stack, thread, low, high⟩ :=
    fillRecord (Eval.preserve run code ex) ex done (by rw [regs]; exact top) read write
  refine ⟨t, run.trans rest, atRet, ?_⟩
  rw [stack, thread, low, high, mem, regs, blank]
  exact ⟨top, rfl, seg.trans tls, lo, hi, rfl, fun why => Bool.noConfusion why⟩

end BtcLean.Impl.ISA.X86.Execute
