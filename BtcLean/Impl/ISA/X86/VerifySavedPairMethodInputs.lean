import BtcLean.Impl.ISA.X86.VerifySavedPairMethodBeginInputs
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputSource

/-!
  # Every selected input row on the flagged writer path

  Run the existing checked input loop with the cursor from the count
  return. Each iteration receives its own service scratch choices.
  At the end the same writer and caller supply the output serializer.

  Checked claims:
  * All selected rows reach the output decision at +960 with their exact byte stream.
  * The original checker, script and output instructions are available there.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Core.Legacy (image selectedInput_valid)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s start out y : State}
  {tx : Tx} {i : Nat} {coin : Coin} {scratch : Memory}
  {first second : Memory} {choices : Nat → Fin 5 → Memory} {size : hash.length = 20}

/-- Every measured count return leads to exactly the effective input
vector for every choice of the writer's private scratch. -/
theorem MethodWritten.writeInputs
    (h : ModeCountWritten method tx i hash signature s start out first second)
    (prior : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (src : InputSource tx.body i coin hash signature out.mem)
    (size : hash.length = 20)
    (choices : Nat → Fin 5 → Memory) :
    ∃ finish, ModeInputsWritten method tx.body i coin hash signature size choices out finish := by
  obtain ⟨y, path, site, mem, offset, ready⟩ := prior.beginInputs h src size
  have count := selectedInput_valid ready.source.valid method.toUInt32
  have pos : InputAt tx.body 0 method y := by
    rw [InputAt, ite_eq_left (Nat.zero_lt_of_lt count)]
    exact .inl site
  obtain ⟨finish, run, dst, cursor⟩ :=
    ready.walk size pos (fun _ _ => offset) (Nat.zero_add _).le choices
  rw [Nat.zero_add, InputAt, ite_eq_right (Nat.lt_irrefl _)] at dst
  rw [Nat.zero_add] at cursor
  exact ⟨finish, ⟨y, path, site, mem, offset, run⟩, dst, cursor⟩

/-- The selected invocation supplies all linked images and the live fields
at the actual end of the input loop. -/
theorem MethodWritten.outputSource
    (h : ModeInputsWritten method tx.body i coin hash signature size choices out y)
    (version : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (count : ModeCountWritten method tx i hash signature s start out first second)
    (bound : signature.length ≤ 520) : ModeOutputSource method tx.body i coin y.mem := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have frame : Scan.Framed d.mem y.mem (scratchAt compactLink) 4896 := by
    intro a k gap
    exact (h.frame a k gap).trans ((count.frame a k gap).trans
      (version.frame a k (gap.storeField 64 4832 (by decide))))
  have src := h.live.source
  exact ⟨src.limits, src.valid, src.caller, src.text, src.writers,
    ((version.decision.memory size bound).source.outputImages size).after frame
      (writable (by decide) (by decide)), h.live.flags, src.guard⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
