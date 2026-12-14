import BtcLean.Impl.ISA.X86.EngineWitnessHashReturned

/-!
  # Preserving the opcode handler's stack across hash calls

  Checked claims:
  * The linked hash prologues and the newobject response keep all
    reads between the saved handler BP and the result allocation.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)
open BtcLean.Impl.ISA.Scan (Framed)

variable {a : Word} {n : Nat} {heap next : Memory} {t u w back : State}

/-- The private stack and all outgoing arguments of the two hash
functions end immediately below the opcode handler's saved BP. -/
def hashScratch : Nat := hashFrame.toNat + 392 - 0x7000

/-- Reads below the new result object and outside the private
hash frame retain their original values. This covers the three
handler slots at +392, +400 and +440 and the original Step frame. -/
def DigestKept (m heap : Memory) : Prop :=
  ∀ a n, RV64.Span (prior 4) a n → DisjointRead 0x7000 hashScratch a n →
    readLE heap a n = readLE m a n

/-- Reads surviving two successive segments survive their composition. -/
theorem DigestKept.trans (x : DigestKept m heap) (y : DigestKept heap next) : DigestKept m next :=
  fun _ _ held gap => (y _ _ held gap).trans (x _ _ held gap)

/-- Any writes confined to the private frame leave these reads intact. -/
theorem DigestKept.stack (frame : Framed m heap a n)
    (lo : 0x7000 ≤ a.toNat) (hi : a.toNat + n ≤ hashFrame.toNat + 392) : DigestKept m heap := by
  intro x k _ gap
  have sub := gap.storeField (a.toNat - 0x7000) n (by unfold hashScratch; omega)
  have eq : (0x7000 : Word) + word (a.toNat - 0x7000) = a := by
    change word 0x7000 + word (a.toNat - 0x7000) = a
    simp only [word, ← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [show (0x7000 : Word) + BitVec.ofNat 64 (a.toNat - 0x7000) = a from eq] at sub
  exact frame _ _ sub

/-- The response allocates above the four previous windows and
the checked caller writes the pointer and link below its saved BP. -/
theorem DigestCall.upper (run : DigestCall sig signature key out t) :
    DigestKept out.mem t.mem := by
  have priorData : DigestKept out.mem (zeroDigest out.mem) :=
    fun _ _ held _ => (digestResumes out).2.2.2.2.2.2.2.read held
  rw [run.memory]
  refine priorData.trans (.stack (a := hashFrame) (n := 392) ?_ (by decide) (by decide))
  unfold hashInvoke
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The SHA-256 prologue and its pushed link are below the handler slots. -/
theorem ShaCall.upper (run : ShaCall sig signature key t u) : DigestKept t.mem u.mem := by
  rw [run.memory]
  refine .stack (a := hashFrame) (n := 328) ?_ (by decide) (by decide)
  unfold shaStores
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- After the SHA-256 response, staging the RIPEMD input and
pushing the next link remain below the handler slots. -/
theorem RipemdCall.upper (run : RipemdCall key u back t) : DigestKept back.mem t.mem := by
  rw [run.memory]
  refine .stack (a := hashFrame) (n := 260) ?_ (by decide) (by decide)
  unfold ripemdStores
  iterate 5 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
