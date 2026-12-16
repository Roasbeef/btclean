import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerSingleByte
import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthStack

/-!
  # The RV64 checker transfers a multi-byte signature

  The call goes through the original memmove stub. The allocation
  excludes the retained vector, so the copy can use the non-overlap
  contract already established for stack payloads.

  Checked claims:
  * The original signature stays live throughout the resolved call.
  * The response copies the entire span, preserves all other memory
    and returns with the next instruction and live registers intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (move)

variable {keep : Word → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Each original signature byte belongs to the live set used to
justify both the allocation and the copy. -/
theorem CodeMemory.signatureSpan (h : CodeMemory hash signature key ptr address array r m) :
    Span (retained ptr address array signature key) ptr signature.length := by
  have src := h.store.contents.2.1.span (ptr := ptr) (bytes := signature) (by simp)
  exact src.mono fun _ hx => .inl (Core.StackItems.mono (fun _ v => .inl v) hx)

omit supplied in
/-- The concrete reply to the checked move stub installs a copy of
the entire signature and preserves every disjoint read. -/
theorem signatureMove (loaded : Memmove.Resolved permissions 0 0x5300 s.mem)
    (pc : s.pc = coreRV64MemmovePLTBase) (ra : s.regs 1 = coreRV64CheckECDSASignatureBase + 260)
    (held : SignatureLive r s.regs n) (dest : s.regs 10 = signatureBuffer)
    (src : s.regs 11 = ptr) (len : s.regs 12 = word n)
    (bulk : 1 < n) (bound : n ≤ 520) (read : Span permissions.readable ptr n)
    (source : Span keep ptr n)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 signatureBuffer n) :
    ∃ t, Memmove.Via permissions keep respond 0x5300 (coreRV64CheckECDSASignatureBase + 260)
        deleteFrame ptr signatureBuffer n s t ∧
      t.pc = coreRV64CheckECDSASignatureBase + 260 ∧ SignatureLive r t.regs n ∧
      Core.Copy.Prefix s.mem t.mem ptr signatureBuffer n n := by
  obtain ⟨image, ex, slot, target, bit⟩ := loaded
  obtain ⟨a, path, atMove, _, _, mem, regs⟩ :=
    Memmove.arrives (r := s.regs) image slot target bit ex
  change CheckedTrace permissions ⟨coreRV64MemmovePLTBase, s.regs, s.mem⟩ a at path
  rw [← pc] at path
  have link := (regs 1 (by decide) (by decide)).trans ra
  have top := (regs 2 (by decide) (by decide)).trans held.1.1
  have dst := (regs 10 (by decide) (by decide)).trans dest
  have start := (regs 11 (by decide) (by decide)).trans src
  have count := (regs 12 (by decide) (by decide)).trans len
  have req : Memmove.Request permissions keep 0x5300 n a := by
    rw [Memmove.Request, top, dst, start, link]
    exact ⟨atMove, by decide, by decide, by decide, bulk, bound, count, read, source,
      fresh.2.1, fresh.1.2.2⟩
  obtain ⟨t, reply, done⟩ := VerifySequencePool.moves keep n a req
  have eq := reply
  rw [respond, ite_eq_left atMove] at eq
  obtain rfl := Option.some.inj eq
  have copy := movePrefix a count (by omega)
  rw [dst, start, mem] at copy
  refine ⟨move a, ⟨a, path, req, link, top, dst, start, reply, done⟩, link, ?_, copy⟩
  change SignatureLive r a.regs n
  unfold SignatureLive CheckerLive
  simp (disch := decide) only [regs]
  exact held

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
