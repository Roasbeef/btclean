import BtcLean.Impl.ISA.RV64.EvalPayloadBoth

/-!
  # Dispatching a push after a second RV64 vector read

  A fitting second token reuses its buffer. A longer token reaches
  both allocator calls before the interpreter sees the result.
  The vector length check depends only on the finish pointer.

  Checked claims:
  * Executable live bytes survive both reader paths.
  * A legal second push reaches the linked copy helper with the
    actual stack end, the second payload and the original stack
    item. The byte cursor advances by the entire second encoding.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor old buf fresh ptr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t call : State} {cap n : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- Live executable code remains mapped across either reader path,
including the deallocation of an earlier, smaller reader buffer. -/
theorem SecondPath.mapped {code : Array (BitVec 8)}
    (path : SecondPath p live response base sp old cap buf n call t)
    (image : Text.Mapped a code call.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  unfold SecondPath at path
  split at path
  · obtain ⟨_, _, _, run, _, step⟩ := path
    exact CheckedTrace.mapped (run.tail step) image ex.2
  obtain ⟨⟨before, ⟨_, u, alloc, release⟩, _, step⟩, _⟩ := path
  have beforeRelease := alloc.mapped image ex span
  unfold GetOp.ViaRelease at release
  split at release
  · exact CheckedTrace.mapped (release.tail step) beforeRelease ex.2
  obtain ⟨_, _, run, _, _, _, _, _, _, _, _, resume, _, last⟩ := release
  have kept := resume.2.2.mapped span (run.mapped beforeRelease ex.2)
  exact CheckedTrace.mapped (last.tail step) kept ex.2

/-- The interpreter passes the full stack's insertion position and
the exact reader vector without changing memory or the counters. -/
def NextCopy (base sp stop cursor buf fresh : Word) (cap : Nat)
    (r : Nat → Word) (item : Script.Token) (m : Memory) (u : State) : Prop :=
  u.pc = base + -0x4b752 ∧ u.regs 1 = base + 1376 ∧ Live r sp u.regs ∧
  u.regs 10 = r 10 ∧ u.regs 11 = fresh + 24 ∧ u.regs 12 = sp + 312 ∧
  u.regs 22 = 0 ∧ u.regs 23 = 1 ∧ u.regs 24 = -1 ∧ u.regs 27 = stop ∧
  readLE u.mem (sp + 208) 8 = cursor + word item.byteSize ∧
  Output.Holds u.mem (u.regs 12) buf (buf + word cap) item.data ∧ u.mem = m

/-- When the next read returns a nonempty push, the size check
uses the new length even if the prior buffer was larger. The call
passes the end of the first element as the insertion position. -/
theorem ReadBack.dispatch
    (state : ReadBack p live base sp guard canary cursor stop buf fresh ptr cap
      r bytes (next :: rest) m t)
    (image : Text.Mapped base coreRV64EvalScript t.mem)
    (exec : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (stack : Span p.readable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read next rest = some (item, suffix))
    (pos : 0 < item.data.length) (bound : item.data.length ≤ 520) :
    ∃ u, CheckedTrace p t u ∧ NextCopy base sp stop cursor buf fresh cap r item t.mem u ∧
      Output.Header u.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds u.mem fresh ptr (ptr + word bytes.length) bytes := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨atTest, ⟨top, gp, tp, stk, obj, err⟩, ver, idx, active, last, refs, _, _,
    minimal, _, _, outcome, vec, full, first, _⟩ := state
  dsimp only at atTest top gp tp stk obj err ver idx active last refs minimal outcome vec full
  dsimp only at first image
  subst pc
  rw [ReadResult, Scan.read, parse] at outcome
  rw [Output.payload, Scan.read, parse] at vec
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have ex : TextAccess p base body.size := ⟨exec.1, fetch⟩
  have opBound := push parse pos
  have size : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have endPtr := vec.1.2.1
    rw [BitVec.add_assoc] at endPtr
    rw [show readLE heap (sp + 320) 8 = buf + word item.data.length from endPtr, vec.1.1,
      BitVec.add_comm buf, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    all_goals omega
  obtain ⟨⟨pc, mid, mem⟩, route, dest, _, _, same, keep⟩ :=
    afterRead (r := rs) (n := item.opcode.toNat) mapped (top.symm ▸ access)
      (top.symm ▸ aligned) outcome.1 ver active (by rw [top]; exact size)
      (by rw [top]; exact outcome.2.1) (by omega) ex
  dsimp only at dest same keep
  rw [ite_eq_right (by omega)] at dest
  subst pc mem
  have cur := (keep 2 (by decide)).trans top
  have headPtr := (keep 9 (by decide)).trans stk
  obtain ⟨u, invoke, dest, link, dst, point, src, same, held⟩ :=
    callCopyFull (r := mid) mapped (cur.symm ▸ access) (cur.symm ▸ aligned)
      (by rw [headPtr]; exact stack) (by rw [headPtr]; exact sa)
      (headPtr.symm ▸ full) (cur.symm ▸ refs) (cur.symm ▸ minimal.trans off) ex
  rw [cur] at src
  refine ⟨u, route.trans invoke, ⟨dest, link, ⟨(held _ (by decide)).trans cur, ?_, ?_,
    (held _ (by decide)).trans headPtr, ?_, ?_⟩, dst.trans headPtr, point, src,
    ?_, ?_, ?_, ?_, ?_, ?_, same⟩, same.symm ▸ full, same.symm ▸ first⟩
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans gp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans tp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans obj)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans err)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans ver)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans idx)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans active)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans last)
  · rw [same]
    exact outcome.2.2
  · rw [same, src]
    exact vec

end BtcLean.Impl.ISA.RV64.Eval.Payload
