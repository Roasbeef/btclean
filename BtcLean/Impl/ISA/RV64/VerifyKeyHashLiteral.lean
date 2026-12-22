import BtcLean.Impl.ISA.RV64.VerifyKeyHashSource

/-!
  # The RV64 Core commitment read

  The direct push selects exactly the twenty bytes between
  OP_HASH160 and OP_EQUALVERIFY. The library returns to the
  interpreter with the vector in the allocated reader buffer.

  Checked claims:
  * The real reader call returns to EvalScript with the selected twenty bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect)

/-- GetScriptOp executes the allocation at the protected depth
and returns with the selected commitment in its result vector. -/
def LiteralRead (ptr address array : Word) (hash signature key : List UInt8)
    (w u : State) (reserved : Word → Prop := live) : Prop :=
  let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
  let keep := protect reserved items array 4
  Eval.Payload.Allocated permissions keep respond coreRV64EvalScriptBase (child sp)
    (reader 20) 20 w u ∧
  Eval.Payload.Read permissions keep coreRV64EvalScriptBase (0x10000 + 2) (reader 20)
    ⟨20, hash⟩ w.regs w.mem u

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the hash result is installed, the linked reader
consumes the next 21 bytes, including the direct push opcode. -/
theorem Continued.readFrom {reserved : Word → Prop} {flags : Word}
    {outer : (Nat → Word) → Memory → Prop}
    (cont : Continued ptr address array hash signature key t w flags outer)
    (run : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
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

/-- The clear-flag continuation reads the same twenty-byte commitment. -/
theorem Continued.read (cont : Continued ptr address array hash signature key t w)
    (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w)
    (size : hash.length = 20) :
    ∃ u, LiteralRead ptr address array hash signature key w u :=
  cont.readFrom run origin.history done supply (fun _ h => h) size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
