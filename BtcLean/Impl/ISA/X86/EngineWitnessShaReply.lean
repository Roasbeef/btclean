import BtcLean.Impl.ISA.X86.EngineWitnessShaEntry
import BtcLean.Impl.ISA.X86.ExecuteShaResult

/-!
  # An explicit x86-64 SHA-256 service

  Checked claims:
  * The service checks Sum256's actual PC and link and bounds the
    input. It writes the digest and all three Go spill words.
  * Callee scratch below RSP can contain arbitrary bytes. Only caller
    reads outside this scratch and the output area are protected.
  * This models a primitive. It makes no claim about FIPS internals.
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

open BtcLean.Impl.ISA.Scan (Framed)

/-- The reserved callee area extends from the goroutine guard up to
the incoming stack pointer, excluding the caller's pushed link. -/
def shaScratch (sp : Word) : Nat := sp.toNat - 0x7000

/-- Every byte below the link in the reserved stack may change. -/
def clobber (m scratch : Memory) (sp : Word) : Memory :=
  fun x => if (x - 0x7000).toNat < shaScratch sp then scratch x else m x

/-- Reads outside the reserved lower stack ignore the arbitrary scratch. -/
theorem clobber_frame (m scratch : Memory) (sp : Word) :
    Framed m (clobber m scratch sp) 0x7000 (shaScratch sp) := by
  intro a n clear
  induction n with
  | zero => rw [readLE, readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [clobber, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- The service uses the incoming registers and memory to compute the
return bytes. Its destination lies just above the return address. -/
def shaEffect (scratch : Memory) (u : State) : Memory :=
  clobber (shaResult u.mem (u.regs 4 + 8) (u.regs 0) (u.regs 3) (u.regs 1)) scratch (u.regs 4)

/-- The reply recognizes one bounded Sum256 call from Hash160 and
poisons all volatile registers after returning the stack result. -/
def shaReply (scratch : Memory) (u : State) : Option State :=
  if u.pc = btcdAMD64Sha256Base ∧
      readLE u.mem (u.regs 4) 8 = btcdAMD64Hash160Base + 48 ∧
      0 < (u.regs 3).toNat ∧ (u.regs 3).toNat ≤ 520 then
    some (resume u 0xdead (shaEffect scratch u))
  else none

variable {t u : State}

/-- The real SHA-256 arguments and the caller's link satisfy the guard
for any allowed contents of the callee's private stack. -/
theorem ShaAt.accept (run : ShaAt m i sig h signature key u) (scratch : Memory) :
    shaReply scratch u = some (resume u 0xdead (shaEffect scratch u)) := by
  obtain ⟨⟨_, _, call⟩, _, pos, bound, size, _⟩ := run
  have len : (u.regs 3).toNat = key.data.length := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply ite_eq_left
  exact ⟨call.pc, call.link, len.symm ▸ pos, len.symm ▸ bound⟩

/-- Only the lower callee stack and the caller's 56 bytes of result
and argument space can be changed by the modeled service. -/
theorem ShaCall.effect (call : ShaCall sig signature key t u) (scratch : Memory) :
    Framed u.mem (shaEffect scratch u) 0x7000 (shaScratch (hashFrame + 160) + 64) := by
  intro a n gap
  have lower : DisjointRead 0x7000 (shaScratch (hashFrame + 160)) a n :=
    fun j hj => (Nat.le_add_right _ 64).trans (gap j hj)
  have higher := gap.storeField (shaScratch (hashFrame + 160) + 8) 56 (by omega)
  rw [shaEffect, call.top, clobber_frame _ _ _ _ _ lower]
  exact shaResult_frame _ _ _ _ _ _ _ higher

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
