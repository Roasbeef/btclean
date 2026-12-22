import BtcLean.Impl.ISA.RV64.VerifyKeyHashLiteral
import BtcLean.Impl.ISA.RV64.VerifyVectorSource
import BtcLean.Impl.ISA.RV64.VerifyVectorAdvance
import BtcLean.Impl.ISA.RV64.VerifyVectorSupply

/-!
  # The direct commitment push after HASH160

  Checked claims:
  * The reader consumes the opcode and all twenty commitment bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protect)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the hash result is installed, the linked reader
consumes the next 21 bytes, including the direct push opcode. -/
theorem VectorContinued.readFrom {reserved : Word → Prop} {flags : Word}
    {outer : (Nat → Word) → Memory → Prop}
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (run : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (done : VectorHashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (sub : ∀ a, live a → reserved a) (size : hash.length = 20) :
    ∃ u, LiteralRead ptr address array hash signature key w u reserved := by
  have mapped := run.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) done.2.2.2.2.1
  obtain ⟨image, ex⟩ := Eval.executableWindow (code := Eval.body) (off := 0)
    (len := 1408) mapped done.2.2.2.2.2.1 rfl (by decide) (by decide) (by decide +kernel)
  obtain ⟨rd, env⟩ := run.inputsFrom origin sub size
  have endAt := (run.scriptEndFrom origin size).1
  have parse : Script.Token.read 20 (hash ++ [136, 172]) = some (⟨20, hash⟩, [136, 172]) := by
    have read := Script.Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size] at read
    exact read
  have len : (20 :: (hash ++ [136, 172])).length = 23 := by simp [size]
  obtain ⟨pc, rs, heap⟩ := w
  obtain ⟨_, start, mem, ctrl, rest, r, _, obj, regs, _⟩ := cont
  dsimp only at start mem ctrl rest regs
  subst pc heap
  have top := regs.1.1
  have src := regs.1.2.2.2.2.1.trans obj
  have last := regs.2.2.2.2
  obtain ⟨_, cursor, ⟨refs, _, _, _, empty⟩, _⟩ := ctrl
  obtain ⟨_, _, runtime, place⟩ := supply
  obtain ⟨buf, u, reach, read⟩ :=
    Eval.Payload.read (r := rs) (base := coreRV64EvalScriptBase) (guard := 0x6028)
      (response := respond) (p := permissions)
      (live := protect reserved [(ptr, signature), (address, key),
        (payload 2, Hash160.hash160 key)] array 4)
      image (by rw [top]; exact readable (by decide))
      (by rw [top]; exact writable (by decide) (by decide)) (by rw [top]; decide)
      (by rw [top]; exact refs) (by rw [src, last]; exact endAt)
      (by rw [src]; exact access (by decide)) (by rw [src]; exact access (by decide))
      ex (by rw [top, len]; exact rd) (by rw [last]; exact rest)
      (by rw [top]; exact cursor) (by rw [top, len]; exact away (by decide))
      (by rw [top]; exact away (by decide)) (by rw [len]; exact readable (by decide))
      parse (by simp [size]) (by rw [top]; exact empty)
      (by rw [top, len]; exact env) (by rw [top]; exact runtime)
  change Eval.Payload.Allocated _ _ _ _ _ _ hash.length _ _ at reach
  rw [top, size] at reach
  obtain ⟨rfl, _, _⟩ := place buf u reach
  exact ⟨u, reach, read⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
