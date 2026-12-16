import BtcLean.Impl.ISA.X86.VerifyUnlockShortPair
import BtcLean.Impl.ISA.X86.VerifyUnlockDerTrace

/-!
  # The checked DER return for variable-width x86-64 integers

  The compact service input has two 32-byte fields. The original
  signature at the DER entry can have a different length. Only
  the compact response uses the synthesized full-width pair.

  Checked claims:
  * The measured compact response determines the parser return with
    the original key and newly installed signature object.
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

variable {hash signature key left right : List UInt8} {i x z : Nat} {deep : Bool}
  {y k b e w q s t u out : State} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The short-form payloads give a successful compact reply on the
actual local bytes. The checked parser returns to its caller with
both the key and the compact signature still in place. -/
theorem AtPair.shortSuccess [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtPair (compactField left) (compactField right) b e q s)
    (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : ShortPair signature.dropLast left right x z)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig s u) :
    ∃ out, ParsedDer sig (compactField left) (compactField right) y b e u out := by
  have l : natOfBytes (compactField left) < groupOrder := by rw [compactField_value]; exact lo
  have r : natOfBytes (compactField right) < groupOrder := by rw [compactField_value]; exact hi
  have post := h.request.parsed pair.compactPair l r reply
  have frame := h.request.frame post
  have kept := nestedFrame (nestedFrame entry.frame h.frame) frame
  obtain ⟨mapped, ex⟩ := ((source.afterVerifier kept).parsers size).der
  obtain ⟨guard, bx, bp, r12, r13, link⟩ := h.savedReply post
  have pc := post.link.1.trans h.request.1.saved.1
  have seg := post.thread.1.trans h.kept.2.2
  have top : u.regs 4 = derSP := by rw [post.link.2, h.request.2.1]; rfl
  have suffix := leaveParsed (f := u.flags) (fs := u.fsBase) mapped ex top post.result
    (readable (by decide)) (by rw [seg]; exact readable (by decide))
    (by rw [seg]; exact guard) (by rw [link]; decide)
  rw [← pc] at suffix
  obtain ⟨before, out, ran, decode, step, site, mem, fs, stack, result, old3, old5,
    old12, old13, old14, old15⟩ := suffix
  have trace : CheckedTrace permissions u out := ran.tail step
  obtain ⟨_, _, _, _, saved14, saved15⟩ := post.kept
  have same := post.keepsKey (by rw [h.request.2.1]; decide) h.request.2.2.1
  refine ⟨out, ⟨before, out, ran, decode, step, rfl⟩, result,
    ⟨old3.trans bx, old5.trans bp, old12.trans r12, old13.trans r13⟩,
    ⟨site.trans link, stack, ⟨(old13.trans r13).trans entry.kept.1,
      ((old14.trans saved14).trans h.kept.1).trans entry.kept.2.1,
      ((old15.trans saved15).trans h.kept.2.1).trans entry.kept.2.2⟩,
      ⟨fs.trans seg, trace.direction.trans post.thread.2⟩, ?_, ?_⟩,
    ⟨(old3.trans bx).trans entry.pointers.1, (old5.trans bp).trans entry.pointers.2.1,
      (old12.trans r12).trans entry.pointers.2.2⟩, ?_, ?_⟩
  · rw [mem]
    exact (entry.saved.after h.frame).after frame
  · rw [mem]
    exact kept
  · rw [mem]
    exact same.trans h.publicKey
  rw [mem, ← h.request.2.2.1, post.installedBytes]
  exact (pair.compactPair.compact l r).mpr ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
