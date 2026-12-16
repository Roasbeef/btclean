import BtcLean.Impl.ISA.X86.EvalPubKeyDerTurn
import BtcLean.Impl.ISA.X86.EvalPubKeyDerField

/-!
  # The finite x86-64 DER field loop

  The same proof handles both sets of registers. Three checked
  iterations account for the exact order of the loads and stores.

  Checked claims:
  * The aligned loop exits with all 24 bytes copied in order.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {m : Memory} {f : Flags} {old r : Nat → Word}
  {base sp fs data : Word} {first : Bool} {n : Nat}

/-- Three checked iterations copy the final 24 bytes of a field,
preserving the live registers and the thread base. -/
theorem CopyLoop.run (h : CopyLoop first old data sp 0 r)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (read : UserSpan p.readable data 32) (write : UserSpan p.writable sp 32) :
    CheckedArrives p ⟨base + loopAt first 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + loopAt first 24 ∧ t.fsBase = fs ∧ t.mem = middle m data sp ∧
      CopyLoop first old data sp 24 t.regs) := by
  obtain ⟨low, a, one, pc1, fs1, mem1, next⟩ :=
    h.step (f := f) (fs := fs) code ex (by decide) read write
  have image := Eval.preserve one code ex
  obtain ⟨_, b, two, pc2, fs2, mem2, after⟩ :=
    next.step (f := a.flags) (fs := a.fsBase) image ex (by decide) read write
  rw [← pc1] at two
  have path : CheckedTrace p a b := two
  obtain ⟨_, c, three, pc3, fs3, mem3, done⟩ :=
    after.step (f := b.flags) (fs := b.fsBase) (Eval.preserve path image ex) ex
      (by decide) read write
  rw [← pc2] at three
  refine ⟨low, c, one.trans (path.trans three), pc3, fs3.trans (fs2.trans fs1), ?_, done⟩
  rw [mem3, mem2, mem1]
  simp only [middle, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
