import BtcLean.Impl.ISA.X86.VerifyUnlockDerReply
import BtcLean.Impl.ISA.X86.EvalPubKeyDerSuccess

/-!
  # From the populated x86-64 compact request to the verifier's next test

  A compact reply may change its scratch and all volatile registers.
  The actual guard and saved words still determine the return path.
  At the return the verifier can read both full objects and the original
  pointer to the signature digest.

  Checked claims:
  * Every admitted in-range compact reply reaches verifier offset 165.
  * The parser returns one with its caller's registers restored.
  * The local objects hold the original key and compact scalar pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out : State} {code : Nat} {output : List UInt8}

/-- The checked DER return restores the caller, including the pointers
and actual object bytes needed by subsequent crypto requests. -/
structure ParsedDer (sig : Nat → Nat → Vector UInt8 64) (left right : List UInt8)
    (y b e u out : State) : Prop where
  /-- The checked suffix runs from the compact reply through RET. -/
  path : Returns permissions u (· = out)
  /-- The integer result of the DER parser is one. -/
  result : out.regs 0 = 1
  /-- The stack restores all four saved registers. -/
  restored : out.regs 3 = e.regs 3 ∧ out.regs 5 = e.regs 5 ∧
    out.regs 12 = e.regs 12 ∧ out.regs 13 = e.regs 13
  /-- The verifier can test the status at the measured return address. -/
  test : AtParserTest y out 165
  /-- The live registers name the signature object, digest and key object. -/
  args : out.regs 3 = verifySP + 64 ∧ out.regs 5 = y.regs 12 ∧ out.regs 12 = verifySP
  /-- All 64 key bytes are still those returned from the SEC1 parser. -/
  publicKey : ShaReply.argument out.mem verifySP 64 = ShaReply.argument b.mem verifySP 64
  /-- All signature bytes are the compact reply for the supplied fields. -/
  compact : CompactResult sig (left ++ right) 1 (ShaReply.argument out.mem (verifySP + 64) 64)

/-- The compact parser may change only lower scratch and the signature object. -/
theorem PairRequest.frame {input : List UInt8} (h : PairRequest input s)
    (post : ParserReply s u code output) :
    Scan.Framed s.mem u.mem 0x27000 984 := by
  intro a n gap
  apply post.frame
  · rw [h.2.1]
    exact fun j hj => (by decide : (derSP - 8).toNat - 0x27000 ≤ 984).trans (gap j hj)
  rw [h.2.2.1]
  exact gap.storeField 912 64 (by decide)

/-- The second parser response also preserves all six DER return words. -/
theorem AtPair.savedReply (h : AtPair left right b e q s) (post : ParserReply s u code output) :
    DerSaved e u.mem := by
  have frame := post.frame
  rw [h.request.2.1, h.request.2.2.1] at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [DerSaved, frame] using h.saved

/-- On two in-range fields the compact response forces an actual
success return, with the signature and key in disjoint live slots. -/
theorem AtPair.success [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtPair left right b e q s) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : Pair32 signature.dropLast left right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig s u) :
    ∃ out, ParsedDer sig left right y b e u out := by
  have post := h.request.parsed pair lo hi reply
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
  exact (pair.compact lo hi).mpr ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
