import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortRightCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPayloads

/-!
  # The RV64 variable-width memcpy service

  Both linked calls use the same resolved memcpy entry and snapshot
  semantics as the full-width calls. The two links select different
  slots. Each actual count fits the selected slot.

  Checked claims:
  * The reached argument ranges are disjoint, readable and writable.
  * The service copies exactly the measured significant bytes.
  * The saved link and nonvolatile registers survive the call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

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


/-- The copy response uses the reached source, destination and count
at the resolved entry. Both ranges have explicit access proofs. -/
structure Moved (upper : Bool) (ptr : Word) (n : Nat) (s t : State) : Prop where
  /-- The measured stub reaches the same memcpy entry and copies the source snapshot. -/
  path : ∃ call, CheckedTrace permissions s call ∧ call.pc = 0x5700 ∧
    Args upper ptr n call.regs ∧ call.mem = s.mem ∧ t = move call ∧
    ∀ u, respond call = some u → u = t
  /-- The original count is positive and fits in the selected half. -/
  size : 0 < n ∧ n ≤ 32
  /-- The aligned call reads and writes disjoint accessible spans. -/
  safe : derFrame.toNat % 16 = 0 ∧ Span permissions.readable ptr n ∧
    Span permissions.writable (scalarTarget upper + word (32 - n)) n ∧
    DisjointRead (scalarTarget upper + word (32 - n)) n ptr n
  /-- The resume address is the selected return link. -/
  pc : t.pc = scalarLink upper
  /-- The copy preserves the nonvolatile registers. -/
  kept : ParserKept s.regs t.regs
  /-- Only the requested bytes change and each one comes from the source. -/
  copied : Core.Copy.Prefix s.mem t.mem ptr (scalarTarget upper + word (32 - n)) n n

variable {upper : Bool} {n : Nat}

/-- The exact copy fits its slot, so every read outside that slot
is unchanged even if the original count was less than 32. -/
theorem Moved.slot (copy : Moved upper ptr n s t) :
    Framed s.mem t.mem (scalarTarget upper) 32 := by
  have bound := copy.size
  exact fun _ _ gap => copy.copied.1 _ _ (gap.storeField (32 - n) n (by omega))

/-- Whenever the original fixed-width responder handles this same
measured entry and link, it supplies exactly the same memory and registers. -/
theorem Args.agrees {call : State} (args : Args upper ptr n call.regs)
    (pc : call.pc = 0x5700) (reply : respond call = some t) : t = move call := by
  rw [respond, pc, args.1] at reply
  cases upper <;> simp (config := { decide := true }) only [scalarLink, ite_true, ite_false,
    false_and, true_and] at reply <;> split_ifs at reply <;> simp_all only [Option.some.injEq]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The verified memcpy stub preserves the reached arguments and
selects a safe copy of the significant bytes into the end of the slot. -/
theorem Args.invoke (args : Args upper ptr n s.regs)
    (pc : s.pc = coreRV64MemcpyPLTBase) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) (fit : 0 < n ∧ n ≤ 32)
    (src : 0x4000000 ≤ ptr.toNat ∧ ptr.toNat + n ≤ 0x90000000) :
    ∃ t, Moved upper ptr n s t := by
  obtain ⟨call, path, entry, mem, kept⟩ := image.memcpy size s.regs
  rw [← pc] at path
  have reached : Args upper ptr n call.regs := by
    simpa (disch := decide) only [Args, kept] using args
  have copy := movePrefix (width := n) call reached.2.2.2.2 (by omega)
  rw [reached.2.2.1, reached.2.2.2.1, mem] at copy
  have base : 0x7000 ≤ (scalarTarget upper).toNat ∧
      (scalarTarget upper).toNat + 32 ≤ 0x8000 := by cases upper <;> decide
  have eq : (scalarTarget upper + word (32 - n)).toNat =
      (scalarTarget upper).toNat + (32 - n) := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨move call, ⟨call, path, entry, reached, mem, rfl, fun _ => reached.agrees entry⟩, fit,
    ⟨by decide, (poolSpan src).mono fun _ live => live.1,
      writable (by omega) (by omega), away (by omega)⟩, reached.1, ?_, copy⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  exact kept j (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
