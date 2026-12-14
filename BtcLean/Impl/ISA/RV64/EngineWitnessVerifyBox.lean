import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyString
import BtcLean.Impl.ISA.RV64.ExecuteVerifyError

/-!
  # The RV64 verification error request

  Checked claims:
  * The helper passes its own three-word error object to convT.
  * The code is the saved EQUALVERIFY code. The message is the
    newly concatenated string, with separate storage for all bytes.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m scratch : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


variable {y : State}


/-- The local error object changes only the three words at the
end of the verification helper's frame. -/
theorem verifyError_framed (m : Memory) :
    Framed m (verifyError m checkSP 21 (window 6) 21) (checkSP + 48) 24 := by
  unfold verifyError
  rw [show checkSP + 48 = checkSP + 48 + 0 from rfl,
    show checkSP + 56 = checkSP + 48 + 8 from rfl,
    show checkSP + 64 = checkSP + 48 + 16 from rfl]
  change Framed _ _ (checkSP + 48) _
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Reading the local object recovers error 21 and its message header. -/
theorem verifyError_read (m : Memory) :
    ErrorAt (verifyError m checkSP 21 (window 6) 21) (checkSP + 48) 21 (window 6) 21 := by
  change readLE _ (checkSP + 48) 8 = _ ∧ readLE _ (checkSP + 56) 8 = _ ∧
    readLE _ (checkSP + 64) 8 = _
  unfold verifyError
  constructor
  · rw [DisjointRead.read_store (by apply separate <;> decide),
      DisjointRead.read_store (by apply separate <;> decide), Scan.read_eight]
  constructor
  · rw [DisjointRead.read_store (by apply separate <;> decide), Scan.read_eight]
  rw [Scan.read_eight]

/-- The call is linked to the verified epilogue, with both the
linked interface table and the supplied size field available. -/
def VerifyBox (b c : State) : Prop :=
  CheckedTrace permissions b c ∧ c.pc = btcdRV64ConvTBase ∧
  c.regs 1 = btcdRV64AbstractVerifyBase + 128 ∧ c.regs 2 = checkSP ∧
  c.regs 27 = 0x6000 ∧ c.regs 10 = errorType btcdRV64ErrorITab ∧ c.regs 11 = checkSP + 48 ∧
  c.mem = verifyError b.mem checkSP 21 (window 6) 21 ∧
  ErrorAt c.mem (c.regs 11) 21 (window 6) 21 ∧ EqualCode c.mem ∧ VerifyFields c.mem

/-- The response is an actual input to the checked stores and
trampoline. The request addresses the helper's saved object. -/
theorem StringReturned.box (reply : StringReturned scratch u a b)
    (bit : CheckedBit s out u) (images : EqualCode u.mem) (fields : VerifyFields u.mem) :
    ∃ c, VerifyBox b c := by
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
    verifyBox code.verify.1 code.verify.2.1 code.convJump.1 code.convJump.2.1
      (outside (by decide) (by decide) code.verify.2.2.1 code.verify.2.2.2)
      (outside (by decide) (by decide) code.convJump.2.2.1 code.convJump.2.2.2)
      (writable (by decide) (by decide)) (by decide) top
      ⟨by decide, readable (by decide)⟩ saved
  rw [← pc] at path
  rw [ptr, width] at mem
  have stable : Core.Heap.Preserved live old 296 b.mem c.mem := by
    rw [mem]
    exact fun _ _ held gap => verifyError_framed _ _ _ (outside (by decide) (by decide) held gap)
  refine ⟨c, path, start, link, stack, g.trans thread, desc, addr, mem, ?_,
    code.after stable, fields.after (kept.trans stable)⟩
  rw [addr, mem]
  exact verifyError_read _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
