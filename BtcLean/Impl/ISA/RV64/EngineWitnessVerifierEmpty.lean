import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLocal

/-!
  # The RV64 constructor after clearing its caller output

  Checked claims:
  * The live error tag selects the loop and the next instruction.
  * Both loops write the full result, retaining both error words.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {b c : State}

/-- The 288-byte output starts above the opcode's saved link. -/
def verifierEmpty (b : State) : Memory :=
  verifierBlank (verifierLocal b) (verifierSP + 296) 36

/-- Both clear paths keep the local record and the caller's stack link. -/
theorem verifierEmpty_framed (b : State) :
    Framed (verifierLocal b) (verifierEmpty b) (verifierSP + 296) 288 :=
  verifierBlank_framed _ _ _ (by decide)

/-- The constructor is at one of the two continuations after clearing
its output. Only the successful one needs the source pointer. -/
structure Emptied (b c : State) : Prop where
  /-- The return from parsing starts this actual checked trace. -/
  trace : CheckedTrace permissions b c
  /-- The error register determines the next instruction. -/
  pc : c.pc = btcdRV64NewBaseSigVerifierBase + (if b.regs 22 = 0 then 426 else 350)
  /-- The two local writes and all stores to the output are reflected in memory. -/
  mem : c.mem = verifierEmpty b
  /-- The stack and thread remain unchanged. -/
  stack : c.regs 2 = verifierSP ∧ c.regs 27 = b.regs 27
  /-- The two words of the error interface survive. -/
  error : c.regs 22 = b.regs 22 ∧ c.regs 23 = b.regs 23
  /-- Success keeps the address of the lower local copy. -/
  src : b.regs 22 = 0 → c.regs 6 = verifierSP + 64

/-- The linked constructor tests the actual interface, then clears
the output through the corresponding loop and tail instructions. -/
theorem emptyOutput (code : ConstructorCode b.mem)
    (pc : b.pc = btcdRV64NewBaseSigVerifierBase + 132) (top : b.regs 2 = verifierSP) :
    ∃ c, Emptied b c := by
  obtain ⟨v, path, here, mem, stack, g, src, tag, obj⟩ := saveLocal code pc top
  have frame : Framed b.mem v.mem (verifierSP + 64) 224 := by
    rw [mem]
    exact verifierLocal_framed _
  have mapped := frame.mapped (code.safe.storeField 64 224 (by decide)) code.1
  let ok := decide (b.regs 22 = 0)
  have test : v.regs 22 = 0 ↔ ok = true := by rw [tag, decide_eq_true_eq]
  obtain ⟨z, trace, atClear, same, sp, tls, ptr, stop, keep, a, d⟩ :=
    verifierTest (w := false) mapped code.2.1 stack src ok test
  dsimp only [makerBase] at trace atClear
  rw [← here] at trace
  rw [← same] at mapped
  obtain ⟨c, stores, done, writes, regs⟩ :=
    zeroVerifierRegion (w := false) mapped code.2.1 (code.safe.storeField 296 288 (by decide))
      (writable (by decide) (by decide)) (by decide) ok atClear ptr stop
  dsimp only [makerBase] at done
  obtain ⟨stack', thread, addr, _, itab, data⟩ := regs
  rw [same, mem] at writes
  refine ⟨c, (path.trans trace).trans stores, ?_, writes,
    ⟨stack'.trans sp, thread.trans (tls.trans g)⟩, ⟨itab.trans (a.trans tag),
      data.trans (d.trans obj)⟩, fun nil => addr.trans (keep (decide_eq_true nil))⟩
  simpa only [ok, decide_eq_true_eq] using done

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
