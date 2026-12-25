import BtcLean.Impl.ISA.Core.Bip143.Operands
import BtcLean.Impl.ISA.RV64.WitnessHashStage

/-!
  # Service calls from RV64 legacy signature hashing

  Each lemma starts at the service entry, so a block may set the registers
  before the call as it likes. The context lies at offset 608 of the frame.

  Checked claims:
  * Write, WriteCompactSize and the output serializer append their bytes.
  * A call changes only the hash context and the stack below the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Core.Bip143 (scriptLength scriptData outputBytes)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp back src len : Word} {tmp : Memory}
  {g : Nat → Word} {bytes input : List UInt8} {t u : State}
  {k : Service} {post : State → Prop}

/-- The offset of the hash context in the frame. -/
def mainAt : Word := 608#64

/-- The ranges that one call may change. -/
def quiet : List (Word × Nat) := [below, (mainAt, 104)]

/-- The hash context in the frame can be passed to every service. -/
theorem mainWriter (env : Env p sp tmp) : Writer p sp mainAt tmp (spots sp quiet) := by
  refine ⟨env, fun r mem => ?_, by simp [spots, quiet], by simp [spots, quiet], by decide,
    by decide, DisjointRead.atOffsets sp (by decide)⟩
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact env.store o.1 o.2 ((by decide : ∀ o ∈ quiet, (o.1 - below.1).toNat + o.2 ≤ 4928) o own)

/-- A service entry reached from the frame is answered at the return
address. -/
theorem serveCall (call : Call k sp g tmp (sp + mainAt) back u) (env : Env p sp tmp)
    (even : (here + back).toNat % 2 = 0) (needs : k.needs p u)
    (writes : ∀ r ∈ k.writes u, r ∈ spots sp quiet)
    (next : ∀ v, Point sp tmp (spots sp quiet) g back v → k.effect u v →
      Served p (library p) post v) :
    Served p (library p) post u := by
  have entry : CoreSha.Entry p u k := by
    refine ⟨call.pc, by rw [call.mem]; exact env.services k, by rw [call.top]; exact env.aligned,
      by rw [call.link]; exact even, ?_⟩
    rw [call.top, below_eq]
    exact ⟨env.load below.1 4096 (by decide), env.store below.1 4096 (by decide)⟩
  have ready : (library p).ready u := ⟨k, entry, needs⟩
  refine .call ready (CoreSha.library_replies ready) fun v reply => ?_
  obtain ⟨ret, all⟩ := reply
  obtain ⟨delta, effect⟩ := all k call.pc
  exact next v ⟨ret.pc.trans call.link, ret.top.trans call.top,
    fun j mem => (ret.kept j mem).trans (call.kept j mem), call.mem ▸ delta.mono writes⟩ effect

/-- Write appends the bytes at its source. -/
theorem serveWrite (call : Call .write sp g tmp (sp + mainAt) back u) (env : Env p sp tmp)
    (even : (here + back).toNat % 2 = 0) (from_ : u.regs 11 = src) (size : u.regs 12 = len)
    (data : Buffered tmp (sp + mainAt) bytes) (arg : ShaReply.argument tmp src len = input)
    (read : Span p.readable src len.toNat) (away : Clear (spots sp quiet) src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64)
    (next : ∀ v, Point sp tmp (spots sp quiet) g back v →
      Buffered v.mem (sp + mainAt) (bytes ++ input) → Served p (library p) post v) :
    Served p (library p) post u := by
  have w := mainWriter env
  have low : DisjointRead (sp + below.1) 4096 src len.toNat :=
    away (sp + below.1, below.2) (by simp [spots, quiet])
  have ctx : DisjointRead (sp + mainAt) 104 src len.toNat :=
    away (sp + mainAt, 104) (by simp [spots, quiet])
  refine serveCall call env even ⟨w.receiver call, ?_⟩ (w.pair call) fun v pt effect => ?_
  · rw [from_, size]
    exact ⟨read, by rw [call.obj]; exact ctx, below_gap call low⟩
  · obtain ⟨grow, -⟩ := effect
    rw [from_, size, call.mem, arg, call.obj] at grow
    exact next v pt (grow bytes data fits)

/-- The CompactSize writer appends the encoded count. -/
theorem serveCount (call : Call .count sp g tmp (sp + mainAt) back u) (env : Env p sp tmp)
    (even : (here + back).toNat % 2 = 0) (from_ : u.regs 11 = src)
    (data : Buffered tmp (sp + mainAt) bytes)
    (arg : CompactSize.encode (UInt64.ofBitVec src) = input)
    (fits : bytes.length + input.length < 2 ^ 64)
    (next : ∀ v, Point sp tmp (spots sp quiet) g back v →
      Buffered v.mem (sp + mainAt) (bytes ++ input) → Served p (library p) post v) :
    Served p (library p) post u := by
  have w := mainWriter env
  refine serveCall call env even (w.receiver call) (w.pair call) fun v pt effect => ?_
  have grow := effect
  simp only [Service.effect] at grow
  rw [from_, arg, call.obj, call.mem] at grow
  exact next v pt (grow bytes data fits)

/-- The constructor installs an empty message. -/
theorem serveConstruct (call : Call .construct sp g tmp (sp + mainAt) back u) (env : Env p sp tmp)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Point sp tmp (spots sp quiet) g back v → Buffered v.mem (sp + mainAt) [] →
      Served p (library p) post v) : Served p (library p) post u := by
  have w := mainWriter env
  refine serveCall call env even (w.receiver call) (w.pair call) fun v pt effect => ?_
  have data : Buffered v.mem (u.regs 10) [] := effect
  rw [call.obj] at data
  exact next v pt data

/-- The output serializer appends the amount and the script field of its
object. The object may lie in the frame. -/
theorem serveOutput {amount obj ptr : Word} {n : Nat}
    (call : Call .output sp g tmp (sp + mainAt) back u) (env : Env p sp tmp)
    (even : (here + back).toNat % 2 = 0) (from_ : u.regs 11 = amount) (at_ : u.regs 12 = obj)
    (data : Buffered tmp (sp + mainAt) bytes) (arg : outputBytes tmp amount obj = input)
    (align : obj.toNat % 8 = 0)
    (own : Span p.readable obj 32) (ownAway : Clear (spots sp quiet) obj 32)
    (len : scriptLength tmp obj = n) (first : scriptData tmp obj = ptr)
    (text : Span p.readable ptr n) (textAway : Clear (spots sp quiet) ptr n)
    (fits : bytes.length + input.length < 2 ^ 64)
    (next : ∀ v, Point sp tmp (spots sp quiet) g back v →
      Buffered v.mem (sp + mainAt) (bytes ++ input) → Served p (library p) post v) :
    Served p (library p) post u := by
  have w := mainWriter env
  have low {a : Word} {k : Nat} (away : Clear (spots sp quiet) a k) :
      DisjointRead (sp + below.1) 4096 a k := away (sp + below.1, below.2) (by simp [spots, quiet])
  have ctx {a : Word} {k : Nat} (away : Clear (spots sp quiet) a k) :
      DisjointRead (sp + mainAt) 104 a k := away (sp + mainAt, 104) (by simp [spots, quiet])
  refine serveCall call env even ?_ (w.pair call) fun v pt effect => ?_
  · refine ⟨w.receiver call, by rwa [at_], ?_⟩
    rw [at_, call.mem, len, first]
    unfold CoreSha.Source
    rw [call.obj]
    exact ⟨⟨own, ctx ownAway, below_gap call (low ownAway)⟩,
      ⟨text, ctx textAway, below_gap call (low textAway)⟩⟩
  · have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 10)
        (outputBytes u.mem (u.regs 11) (u.regs 12)) := effect
    rw [from_, at_, call.mem, arg, call.obj] at grow
    exact next v pt (grow bytes data fits)

end BtcLean.Impl.ISA.RV64.CoreLegacy
