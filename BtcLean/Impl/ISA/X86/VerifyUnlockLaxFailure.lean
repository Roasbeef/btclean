import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLeave
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReturn

/-!
  # Malformed signatures at the x86-64 verifier

  The measured input is the signature before its hash method.
  All admitted initial compact responses leave it readable.

  Checked claims:
  * The original operand survives the local frame.
  * Independent syntax failure gives the actual zero return at +165.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

variable {e q w out : State}

open BtcLean.Secp256k1

/-- The original signature without its method lies entirely outside the
parser frame and supplies up to 519 bytes after compact initialization. -/
theorem AtDerEntry.laxFields (entry : AtDerEntry signature y b e)
    (bound : signature.length ≤ 520) (frame : Scan.Framed e.mem m 0x27000 984) :
    UserSpan permissions.readable (payload 4) signature.dropLast.length ∧
      FieldAt m (payload 4) signature.dropLast ∧ signature.dropLast.length ≤ 520 := by
  have input := entry.data.2
  rw [entry.args.2.1] at input
  have gap : DisjointRead 0x27000 984 (payload 4) 520 :=
    separate (by decide) (by decide) (by decide)
  have small : signature.dropLast.length ≤ 520 := by rw [List.length_dropLast]; omega
  have wide : UserSpan permissions.readable (payload 4) 520 := readable (by decide)
  exact ⟨by simpa using wide.field 0 _ (by simpa using small),
    fun j hj => (frame.byte gap (i := j) (by omega)).trans (input j hj), small⟩

/-- Every admitted initialization response followed by a malformed
signature returns zero through the checked verifier link. -/
theorem AtCompact.rejectLax [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtCompact e w) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (bound : signature.length ≤ 520)
    (bad : Der.parseLax signature.dropLast = none) (reply : CompactReply w q) :
    ∃ out, DerRejected y e q out := by
  have post := reply.zeroes
  have frame := h.request.frame reply
  have kept := nestedFrame (nestedFrame entry.frame h.frame) frame
  obtain ⟨mapped, ex⟩ := ((source.afterVerifier kept).parsers size).der
  obtain ⟨guard, bx, bp, r12, r13, link⟩ := h.saved.afterReply h.request reply
  have pc := post.link.1.trans h.request.1.saved.1
  have seg := post.thread.1.trans h.thread
  have top : q.regs 4 = derSP := by rw [post.link.2, h.request.2.1]; rfl
  have fields := entry.laxFields bound (fun a n gap => (frame a n gap).trans (h.frame a n gap))
  have length := post.kept.1.trans (h.length.trans entry.args.2.2)
  have start := post.kept.2.1.trans (h.pointers.1.trans entry.args.2.1)
  obtain ⟨_, i, run, same, thread, endpc, value, stack, _, _, _, keep14, keep15⟩ :=
    rejectHeaders (f := q.flags) (fs := q.fsBase) mapped ex start length
      fields.1 fields.2.1 fields.2.2 bad
  rw [← pc] at run
  have after : CheckedTrace permissions q i := run
  have suffix := leaveFailed (r := i.regs) (f := i.flags) (fs := q.fsBase)
    mapped ex (stack.trans top) value
    (readable (by decide)) (by rw [seg]; exact readable (by decide))
    (by rw [seg]; exact guard) (by rw [link]; decide)
  have ident : (⟨coreAMD64ParseDerLaxBase + 416, i.regs, i.flags, q.mem, q.fsBase⟩ : State) = i :=
    by rw [← endpc, ← same, ← thread]
  rw [ident] at suffix
  obtain ⟨before, out, ran, decode, step, site, mem, fs, stack, result, old3, old5,
    old12, old13, old14, old15⟩ := suffix
  have trace : CheckedTrace permissions q out := (after.trans ran).tail step
  obtain ⟨_, _, _, _, saved14, saved15⟩ := post.kept
  refine ⟨out, ⟨before, out, after.trans ran, decode, step, rfl⟩, result,
    ⟨old3.trans bx, old5.trans bp, old12.trans r12, old13.trans r13⟩,
    site.trans link, stack,
    ⟨(old13.trans r13).trans entry.kept.1,
      (((old14.trans keep14).trans saved14).trans h.kept.1).trans entry.kept.2.1,
      (((old15.trans keep15).trans saved15).trans h.kept.2).trans entry.kept.2.2⟩,
    ⟨fs.trans seg, trace.direction.trans post.thread.2⟩, ?_, ?_⟩
  · rw [mem]
    exact (entry.saved.after h.frame).after frame
  rw [mem]
  exact kept

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
