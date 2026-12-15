import BtcLean.Impl.ISA.RV64.EngineWitnessFindAt

/-!
  # A bounded move from RV64 findAndDelete

  The two copy sites share the same byte effect and differ only in
  their linked continuations. The response models the runtime leaf.

  Checked claims:
  * Each ordinary checked trace is also a trace with this service.
  * Every admitted move copies exactly the original requested bytes
    and preserves the rest of memory.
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

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- Both call sites may invoke the mapped byte mover with the current
stack and goroutine. Its source and destination are bounded ranges
of the original program and the separate 25-byte output array.
The reply resumes at the reached link and writes only the indicated range. -/
def FindMove (s t : State) : Prop :=
  s.pc = btcdRV64MemmoveBase ∧
  (s.regs 1 = btcdRV64FindAndDeleteBase + 212 ∨ s.regs 1 = btcdRV64FindAndDeleteBase + 428) ∧
  s.regs 2 = findSP ∧ s.regs 27 = 0x6000 ∧
  Loaded live old s.mem btcdRV64MemmoveBase btcdRV64Memmove
    (TextAccess permissions btcdRV64MemmoveBase btcdRV64Memmove.size) ∧
  (∃ src dst : Nat, src + (s.regs 12).toNat ≤ 25 ∧ dst + (s.regs 12).toNat ≤ 25 ∧
    s.regs 11 = 0x9000 + word src ∧ s.regs 10 = deletionPtr + word dst) ∧
  Span permissions.readable (s.regs 11) (s.regs 12).toNat ∧
  Span permissions.writable (s.regs 10) (s.regs 12).toNat ∧
  t = resume s 0xdead (LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12))

/-- Only a checked instruction or the bounded runtime move can advance this trace. -/
abbrev FindTrace := Relation.ReflTransGen (fun s t => CheckedStep permissions s t ∨ FindMove s t)

/-- A checked path needs no runtime edge. -/
theorem FindTrace.checked (path : CheckedTrace permissions s t) : FindTrace s t := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.inl step)

/-- Each byte of the destination is the corresponding original
source byte, and disjoint reads are unchanged. -/
theorem FindMove.effect (move : FindMove s t) :
    Framed s.mem t.mem (s.regs 10) (s.regs 12).toNat ∧
    ∀ i, i < (s.regs 12).toNat →
      t.mem (s.regs 10 + word i) = s.mem (s.regs 11 + word i) := by
  rw [move.2.2.2.2.2.2.2.2]
  exact ⟨LegacyBuffer.move_frame _ _ _ _, fun i hi => LegacyBuffer.move_byte i hi⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
