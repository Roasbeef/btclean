import BtcLean.Impl.ISA.X86.VerifyUnlockStrictReply
import BtcLean.Impl.ISA.X86.VerifyUnlockDerTrace
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictReturn

/-!
  # The x86-64 DER exit after a final compact call

  A reset uses a different checked return address, but restores the
  same saved checker and parser stack as a successful direct call.

  Checked claims:
  * Any admitted final compact reply yields the parser result on
    the retained pair, including the reset to two zero values.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- Both compact continuations restore the DER caller and retain
the parsed key and the final in-range signature object. -/
theorem StrictRequest.successFor [supplied : Core.CallerMemory (BitVec 64)]
    (h : StrictRequest reset
      (compactField (keptDigits left right) ++ compactField (keptDigits right left)) b e t s)
    (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : Pair32 (compactBody (keptDigits left right) (keptDigits right left))
      (compactField (keptDigits left right)) (compactField (keptDigits right left)))
    (reply : PairReply sig s u) :
    ∃ out, ParsedDer sig (compactField (keptDigits left right))
      (compactField (keptDigits right left)) y b e u out := by
  obtain ⟨live, pc, top, status, rax, result⟩ := h.resume reply
  have eq := ((pair.compact (retained_bound left right)
    (retained_bound right left)).mp result).1
  subst status
  have kept := nestedFrame entry.frame live.frame
  obtain ⟨mapped, ex⟩ := ((source.afterVerifier kept).parsers size).der
  obtain ⟨guard, bx, bp, r12, r13, link⟩ := live.saved
  have seg := live.thread.1
  have suffix : Returns permissions u (fun t =>
      t.pc = readLE u.mem (derSP + 120) 8 ∧ t.mem = u.mem ∧ t.fsBase = u.fsBase ∧
      t.regs 4 = derSP + 128 ∧ t.regs 0 = 1 ∧ t.regs 3 = readLE u.mem (derSP + 88) 8 ∧
      t.regs 5 = readLE u.mem (derSP + 96) 8 ∧ t.regs 12 = readLE u.mem (derSP + 104) 8 ∧
      t.regs 13 = readLE u.mem (derSP + 112) 8 ∧
      t.regs 14 = u.regs 14 ∧ t.regs 15 = u.regs 15) := by
    cases reset
    · have step := leaveParsed (f := u.flags) (fs := u.fsBase) mapped ex top rax
        (readable (by decide)) (by rw [seg]; exact readable (by decide))
        (by rw [seg]; exact guard) (by rw [link]; decide)
      change u.pc = coreAMD64ParseDerLaxBase + 782 at pc
      rw [← pc] at step
      exact step
    · have step := leaveReset (f := u.flags) (fs := u.fsBase) mapped ex top
        (readable (by decide)) (by rw [seg]; exact readable (by decide))
        (by rw [seg]; exact guard) (by rw [link]; decide)
      change u.pc = coreAMD64ParseDerLaxBase + 408 at pc
      rw [← pc] at step
      exact step
  obtain ⟨before, out, ran, decode, step, site, mem, fs, stack, success, old3, old5,
    old12, old13, old14, old15⟩ := suffix
  have trace : CheckedTrace permissions u out := ran.tail step
  refine ⟨out, ⟨before, out, ran, decode, step, rfl⟩, success,
    ⟨old3.trans bx, old5.trans bp, old12.trans r12, old13.trans r13⟩,
    ⟨site.trans link, stack, ⟨(old13.trans r13).trans entry.kept.1,
      (old14.trans live.kept.1).trans entry.kept.2.1,
      (old15.trans live.kept.2).trans entry.kept.2.2⟩,
      ⟨fs.trans seg, trace.direction.trans live.thread.2⟩, ?_, ?_⟩,
    ⟨(old3.trans bx).trans entry.pointers.1, (old5.trans bp).trans entry.pointers.2.1,
      (old12.trans r12).trans entry.pointers.2.2⟩, ?_, ?_⟩
  · rw [mem]
    exact entry.saved.after live.frame
  · rw [mem]
    exact kept
  · rw [mem]
    exact live.key
  rw [mem]
  exact result

/-- A strict layout supplies the same retained compact pair after
the direct call or the reset call. -/
theorem StrictRequest.success [supplied : Core.CallerMemory (BitVec 64)]
    (h : StrictRequest reset
      (compactField (keptDigits left right) ++ compactField (keptDigits right left)) b e t s)
    (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : StrictFields signature.dropLast left right x z)
    (reply : PairReply sig s u) :
    ∃ out, ParsedDer sig (compactField (keptDigits left right))
      (compactField (keptDigits right left)) y b e u out :=
  h.successFor entry source size pair.compactPair reply

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
