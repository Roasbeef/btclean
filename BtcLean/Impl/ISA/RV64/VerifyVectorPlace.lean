import BtcLean.Impl.ISA.RV64.VerifyKeyHashPlace
import BtcLean.Impl.ISA.RV64.VerifyVectorReadCalls
import BtcLean.Impl.ISA.RV64.VerifyVectorReadLayout

/-!
  # The linked in-place push

  Checked claims:
  * The measured interpreter installs the commitment in the fourth slot and passes the depth check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {z w u y t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- From the reached reader return the payload dispatch allocates
one new payload, copies the commitment and passes the size test. -/
theorem LiteralRead.vectorPlaceFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (done : VectorHashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    ∃ dst z, Placed ptr address array dst hash signature key u z reserved := by
  have layout := run.vectorLayoutFrom cont stack origin done res size
  obtain ⟨alloc, lib⟩ := run.vectorCallsFrom cont stack origin supply res size
  obtain ⟨_, _, _, _, _, _, _, _, regs, _⟩ := cont
  have state := run.registers regs
  have top := state.1.1
  have parse : Script.Token.read 20 (hash ++ [136, 172]) = some (⟨20, hash⟩, [136, 172]) := by
    have read := Script.Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size] at read
    exact read
  obtain ⟨_, pc, _, _, ok, opcode, _⟩ := run
  rw [regs.1.1] at opcode
  obtain ⟨site, rs, heap⟩ := u
  dsimp only at pc
  subst site
  obtain ⟨dst, y, path, _, check, result⟩ :=
    Eval.Payload.sparePush (bias := 0) (fn := 0x5300) (response := respond) layout ok
      state.2.1 state.2.2.2.1 (by rw [top]; exact opcode) parse (by simp [size])
      (by simp [size]) (by rw [top]; exact alloc.request) lib
  obtain ⟨z, tail, atEnd, held, active, _, placed⟩ :=
    Eval.Payload.spareLimit layout path check result
  rw [top] at path
  exact ⟨dst, z, ⟨y, path, tail⟩, atEnd, held, active, placed⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
