import SailExecuteKeyVerifyString

/-!
  # The paired error conversion call

  The checked stack stores prepare a new three-word error using
  the earlier return and saved error number.

  Checked claims:
  * Each string response leads to the actual conversion entry
    with the same fields and accessible descriptors.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live separate writable outside)
open EngineWitness.Split (regs)
open PushFixture (ram below)
open EngineWitness.KeyHash (EqualCode equalWindow checkSP CheckedBit VerifyFields StringReturned
  VerifyBox verifyError_framed verifyError_read)
open Execute (verifyBox)

set_option maxRecDepth 65536

variable {u a b s out : State} {stringScratch : Memory}

/-- The paired caller boxes its actual local error record.
The source and runtime type descriptor are readable. -/
def PairedBox (b c : State) : Prop :=
  Relation.ReflTransGen (PairedIn ram BooleanImages) b c ∧ VerifyBox b c ∧
    Span ram.readable (c.regs 11) 24 ∧ Span ram.readable (c.regs 10) 8

/-- Each returned concatenation reaches the measured conversion
request with the error number and the actual string header. -/
theorem boxCall (reply : StringReturned stringScratch u a b)
    (bit : CheckedBit s out u) (images : EqualCode u.mem) (fields : VerifyFields u.mem) :
    ∃ c, PairedBox b c := by
  obtain ⟨z, ⟨_, _, _, addr, sp, g, name, length, _, _, _⟩, spill⟩ := id reply
  have pc : b.pc = btcdRV64AbstractVerifyBase + 106 := spill.pc.trans addr
  have regs : b.regs = z.regs := spill.regs
  have top := (congrFun regs 2).trans sp
  have thread := (congrFun regs 27).trans g
  have ptr := (congrFun regs 10).trans name
  have width := (congrFun regs 11).trans length
  have kept : Core.Heap.Preserved live old 296 u.mem b.mem :=
    fun _ _ held gap => reply.read (outside (by decide) (by decide) held gap)
      (outside (by decide) (by decide) held gap)
      ((equalWindow 6 (by decide) 21 (by decide)).apart held)
  have code := images.after kept
  have saved : readLE b.mem (checkSP + 96) 8 = 21 :=
    (reply.read (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide)).trans bit.saved.2.2.1
  obtain ⟨c, path, start, link, stack, g, desc, addr, mem⟩ :=
    verifyBox (p := booleanPolicy) code.verify.1 (member_access .verify code.verify.2.1)
      code.convJump.1 (member_access .convert code.convJump.2.1)
      (outside (by decide) (by decide) code.verify.2.2.1 code.verify.2.2.2)
      (outside (by decide) (by decide) code.convJump.2.2.1 code.convJump.2.2.2)
      (writable (by decide) (by decide)) (by decide) top
      ⟨by decide, below (by decide)⟩ saved
  rw [← pc] at path
  rw [ptr, width] at mem
  have stable : Core.Heap.Preserved live old 296 b.mem c.mem := by
    rw [mem]
    exact fun _ _ held gap => verifyError_framed _ _ _ (outside (by decide) (by decide) held gap)
  obtain ⟨run, paired⟩ := booleanStep (booleanLoaded code) path (by rw [start]; decide)
  refine ⟨c, paired, ⟨run, start, link, stack, g.trans thread, desc, addr, mem, ?_,
    code.after stable, fields.after (kept.trans stable)⟩, ?_, ?_⟩
  · rw [addr, mem]
    exact verifyError_read _
  · rw [addr]
    exact below (by decide)
  rw [desc]
  exact below (by decide +kernel)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.boxCall

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
