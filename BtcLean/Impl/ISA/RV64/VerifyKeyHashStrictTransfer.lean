import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortCalls
import BtcLean.Impl.ISA.Core.SecpStrictReadback

/-!
  # RV64 scalar copies with an empty significant part

  An INTEGER encoding of zero ends the scan at the byte after
  its sole zero. The linked caller still reaches the copy service.
  The same snapshot operation performs zero accesses.

  Checked claims:
  * The measured use of the service has a witness for each count from zero to 32.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {script signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

/-- A measured copy uses the existing positive-count rule or
the same resolved service with count zero. The latter performs
no read or write and returns to the same selected link. -/
inductive Transfer (upper : Bool) (ptr : Word) (n : Nat) (s t : State) : Prop where
  /-- The positive copy reads and writes its two measured ranges. -/
  | positive (copy : Moved upper ptr n s t)
  /-- The zero-byte copy still reaches the resolved memcpy call. -/
  | empty (zero : n = 0)
      (path : ∃ call, CheckedTrace permissions s call ∧ call.pc = 0x5700 ∧
        Args upper ptr 0 call.regs ∧ call.mem = s.mem ∧ t = move call ∧
        ∀ u, respond call = some u → u = t)
      (safe : derFrame.toNat % 16 = 0 ∧ Span permissions.readable ptr 0 ∧
        Span permissions.writable (scalarTarget upper + 32) 0 ∧
        DisjointRead (scalarTarget upper + 32) 0 ptr 0)
      (pc : t.pc = scalarLink upper) (kept : ParserKept s.regs t.regs)
      (same : t.mem = s.mem)

variable {upper : Bool} {n : Nat}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For any fitting count the measured arguments and image give
a concrete service call, including when no significant byte remains. -/
theorem invoke (args : Args upper ptr n s.regs)
    (pc : s.pc = coreRV64MemcpyPLTBase) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) (fit : n ≤ 32)
    (src : 0x4000000 ≤ ptr.toNat ∧ ptr.toNat + n ≤ 0x90000000) :
    ∃ t, Transfer upper ptr n s t := by
  by_cases pos : 0 < n
  · obtain ⟨t, copy⟩ := args.invoke pc image size ⟨pos, fit⟩ src
    exact ⟨t, .positive copy⟩
  have zero : n = 0 := by omega
  subst n
  obtain ⟨call, path, entry, mem, kept⟩ := image.memcpy size s.regs
  rw [← pc] at path
  have reached : Args upper ptr 0 call.regs := by
    simpa (disch := decide) only [Args, kept] using args
  have bound : (scalarTarget upper + 32).toNat ≤ 0x8000 := by cases upper <;> decide
  refine ⟨move call, .empty rfl ⟨call, path, entry, reached, mem, rfl,
    fun _ => reached.agrees entry⟩ ⟨by decide, (poolSpan src).mono fun _ live => live.1,
      writable (by cases upper <;> decide) (by omega), away (by omega)⟩ reached.1 ?_ ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact kept j (by omega) (by omega)
  funext j
  simp [move, reached.2.2.2.2, word, mem]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
