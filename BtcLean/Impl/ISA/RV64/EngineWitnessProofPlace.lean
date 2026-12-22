import BtcLean.Impl.ISA.RV64.EngineWitnessProofReady
import BtcLean.Impl.ISA.RV64.EngineWitnessSigStored

/-!
  # RV64 CHECKSIG places the measured result

  Checked claims:
  * The true arm publishes the new single byte and the false arm a nil slice.
  * Both use the same capacity, write-barrier and checked return instructions.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The true arm can publish its one-byte allocation directly. -/
theorem TrueReady.placeWith {bits : Word}
    (ready : TrueReady a v t bits) (code : CheckSigCode a.mem)
    (env : Setup permissions live old a.mem) :
    ∃ f, SigPlaced t f acceptedPtr 1 :=
  ready.outer.placeWith code env ready.link
    ⟨t, .refl, ready.pc, ready.caller.1, ready.caller.2, ready.vm, ready.ptr, ready.len, rfl⟩

/-- The clear-flag handler publishes the allocated byte. -/
theorem TrueReady.place (ready : TrueReady a v t) (code : CheckSigCode a.mem)
    (env : Setup permissions live old a.mem) :
    ∃ f, SigPlaced t f acceptedPtr 1 :=
  ready.placeWith code env

/-- After a genuine negative ECDSA result, the checked legacy tests
choose the nil slice without calling a Boolean allocator. -/
theorem ProofHandler.negativeWith {bits : Word}
    (entered : ProofHandler a y signature false bits)
    (mask : (bits &&& 512) = 0)
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ f, SigPlaced y f 0 0 := by
  apply entered.outer.placeWith code env entered.link
  have image := code.handler.after entered.outer.kept
  obtain ⟨t, start, atTest, caller, tg, bit, len, engine, same⟩ :=
    proofReload (r := y.regs) image.1 image.2.1
      (by rw [entered.caller.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [entered.caller.1]; exact ⟨by decide, readable (by decide)⟩)
  rw [← entered.pc] at start
  rw [entered.caller.1, entered.saved.1] at engine
  rw [entered.caller.1, entered.saved.2] at len
  obtain ⟨u, enter, pc, stack, thread, vm, result, mem⟩ :=
    sigContext (r := t.regs) (same.symm ▸ image.1) image.2.1
      (readable (by decide)) (by decide) engine (bit.trans entered.bit)
      (same.symm ▸ entered.outer.legacy)
  rw [← atTest] at enter
  have path : CheckedTrace permissions y u := start.trans enter
  have eq := mem.trans same
  obtain ⟨v, next, last, sp, g, recv, ptr, width, heap⟩ :=
    sigFalseWith (path.mapped image.1 image.2.1.2) image.2.1
      (readable (by decide)) (by decide) vm result (eq.symm ▸ entered.outer.flags) mask
  rw [← pc] at next
  exact ⟨v, path.trans next, last, sp.trans (stack.trans (caller.trans entered.caller.1)),
    g.trans (thread.trans (tg.trans entered.caller.2)), recv, ptr, width, heap.trans eq⟩

/-- With clear flags the failed equation publishes a nil slice. -/
theorem ProofHandler.negative (entered : ProofHandler a y signature false)
    (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ f, SigPlaced y f 0 0 :=
  entered.negativeWith (by decide) code env

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
