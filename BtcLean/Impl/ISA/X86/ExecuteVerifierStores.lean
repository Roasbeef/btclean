import BtcLean.Impl.ISA.X86.ExecuteVerifierFill

/-!
  # The x86-64 base verifier record

  Checked claims:
  * The receiver and both scriptSig arguments supply the record.
    Across the complete write path only RCX changes.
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


/-- These are the fourteen stores in the successful path, in execution order. -/
def recordStores (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := keyFields m sp (r 1)
  let b := prefixFields a sp r
  lastFields b sp (put r 1 (readLE a (sp + 216) 8))

/-- The linked stores reach the successful return block without
another library call or any change to the stack pointer. -/
theorem fillRecord
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64ParseBaseSigVerifierBase + 291)
    (top : s.regs 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (write : UserSpan p.writable sp 192) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64ParseBaseSigVerifierBase + 413 ∧
      t.fsBase = s.fsBase ∧ t.mem = recordStores s.mem sp s.regs ∧
      t.regs 4 = s.regs 4 ∧ t.regs 14 = s.regs 14 ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 := by
  obtain ⟨_, u, a, first, fs, m1, r1⟩ :=
    writeKeyFields (f := s.flags) (fs := s.fsBase) code ex top read write
  rw [← pc] at a
  have path : CheckedTrace p s u := a
  obtain ⟨_, v, b, second, seg, m2, r2⟩ :=
    writePrefix (f := u.flags) (fs := u.fsBase) (r := u.regs) (Eval.preserve path code ex) ex
      (by rw [r1]; exact top) read write
  rw [← first] at b
  have both := path.trans b
  obtain ⟨_, t, c, third, tls, m3, r3⟩ :=
    writeLast (f := v.flags) (fs := v.fsBase) (r := v.regs) (Eval.preserve both code ex) ex
      (by rw [r2, r1]; exact top) write
  rw [← second] at c
  refine ⟨t, both.trans c, third, tls.trans (seg.trans fs), ?_⟩
  rw [m3, r3, m2, r2, m1, r1]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
