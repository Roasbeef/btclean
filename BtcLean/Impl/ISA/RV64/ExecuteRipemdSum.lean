import BtcLean.Impl.ISA.RV64.ExecuteRipemdInvoke

/-!
  # The checked RV64 call to the RIPEMD-160 Sum method

  Checked claims:
  * Execution from the Write return clears a twenty-byte result area.
  * The wrapper passes the same receiver to Sum with an empty
    output slice of capacity twenty and links back at +346.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The caller's twenty byte stores leave the receiver and the saved
link untouched. The next call supplies the original receiver and the
empty slice backed by those twenty bytes. -/
theorem invokeSum (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base + 254, r, m⟩ (fun t =>
      t.pc = btcdRV64RipemdSumBase ∧ t.regs 1 = btcdRV64Ripemd160Base + 346 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 64 ∧ t.regs 11 = sp + 44 ∧
      t.regs 12 = 0 ∧ t.regs 13 = 20 ∧ t.mem = shaClearBytes m (sp + 44) 20) := by
  iterate 20
    rv_block mapped
    simp only [top, BitVec.reduceAdd]
    apply ripemdStore mapped safe write aligned (by decide) (by decide) (by decide)
    intro mapped
  rv_block mapped
  refine ⟨_, .refl, rfl, rfl, top, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · exact congrArg (· + 64) top
  simp [shaClearBytes, word, BitVec.add_assoc]

end BtcLean.Impl.ISA.RV64.Execute
