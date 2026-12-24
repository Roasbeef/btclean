import BtcLean.Impl.ISA.RV64.EvalPayloadData

/-!
  # Loop state after the first nonempty push on RV64

  The reader retains its allocation. The main stack owns a distinct
  copy of the payload. Neither allocation is released on the path
  back to the reader.

  Checked claims:
  * The interpreter is active at opcode position one with zero
    counted operations, an empty alternate stack and the advanced cursor.
  * Both vector headers, both payloads, the guard, the original saved
    words and the caller's protected reads survive the loop transition.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base fn sp guard canary data stop ptr buf fresh : Word} {k : Nat}
  {r : Nat → Word} {m : Memory} {s t : State} {token : Script.Token}

/-- The live state on return to the loop with a reader allocation and
one copied item. The cursor is a byte offset while position counts tokens. -/
def Following (p : Permissions) (live : Word → Prop)
    (base sp guard canary cursor stop buf fresh ptr : Word)
    (r : Nat → Word) (bytes : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = base + 372 ∧ Live r sp t.regs ∧ t.regs 22 = 0 ∧ t.regs 23 = 1 ∧
  t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
  readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = 0 ∧
  readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧ readLE t.mem (sp + 208) 8 = cursor ∧
  readLE t.mem (sp + 336) 8 = 0 ∧ readLE t.mem (sp + 344) 8 = 0 ∧
  Output.Holds t.mem (sp + 312) buf (buf + word bytes.length) bytes ∧
  Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh ptr (ptr + word bytes.length) bytes ∧
  CopiedReads live r sp m t.mem ∧ Canary p t.mem base sp guard canary r ∧
  ∃ saved, Saved saved sp canary r ∧ ∀ off : Word, 1624 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
    readLE t.mem (sp + off) 8 = readLE saved (sp + off) 8

/-- After inserting the first token of a longer script the linked code
checks the stack limit and returns to the loop with the original saved
state and both vectors holding the same payload. -/
theorem following
    (env : Inputs p live m base sp guard data k)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (text : Text.Mapped base coreRV64EvalScript m)
    (more : (data + word token.byteSize).toNat < stop.toNat)
    (first : Allocated p live response base sp buf token.data.length ⟨base, r, m⟩ s)
    (ready : Ready p live base sp guard canary data stop buf token r m s)
    (refs : References s.mem sp) (policy : readLE s.mem (sp + 112) 8 = r 12 &&& 64)
    (calls : Insertion p live response base fn sp buf fresh ptr token.data.length s t)
    (filled : StackCopy.Filled (withBuffer live buf token.data.length) s.regs
      (sp + -112) fresh ptr s.mem token.data t) :
    CheckedArrives p t (Following p live base sp guard canary (data + word token.byteSize)
      stop buf fresh ptr r token.data m) := by
  obtain ⟨_, link, ⟨top, gp, tp, stack, obj, err⟩, dst, _, src, ver, index, _, last,
    depth, count, cursor, _, reader, vec, args, prior, saved, frame, exit, kept, _⟩ := ready
  obtain ⟨pc, regs, after⟩ := t
  obtain ⟨addr, restored, header, item, preserve⟩ := filled
  dsimp only at addr restored header item preserve
  rw [link] at addr
  subst pc
  rw [dst] at header preserve
  rw [src] at vec
  have keep : Eval.Copy.Kept live sp (r 10) s.mem after :=
    fun a n span => preserve a n (span.mono (fun _ h => .inl h))
  have slot := Eval.Copy.slot keep copy.reserved
  obtain ⟨_, st, g, th, _, stk, object, error, _, _, version, pos, _, _, _, endReg⟩ := restored
  have cur := stk.trans stack
  have head : Output.Header after (regs 9) fresh (fresh + 24) (fresh + 24) := cur.symm ▸ header
  obtain ⟨inv, read⟩ := Eval.Copy.inverse copy args keep
  unfold Allocated at first
  have image := calls.mapped (first.mapped text exit.exec copy.reserved.image)
    exit.exec copy.reserved.image
  have same (off : Word) (lo : 336 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :
      readLE after (sp + off) 8 = readLE prior (sp + off) 8 :=
    (slot off hi).trans (kept.slot env.caller off hi (by omega) (by omega))
  have alt := (same 336 (by decide) (by decide)).trans exit.alt
  have endAlt := (same 344 (by decide) (by decide)).trans exit.last
  have nextPc := (slot 208 (by decide)).trans cursor
  obtain ⟨next, trace, advance, active, held⟩ :=
    copyNext (n := 1) (pos := 0) image exit.exec exit.access exit.aligned alt endAlt
      (st.trans top) (by rw [cur]; exact copy.copy.stackVec.2.1)
      (by rw [cur]; exact copy.copy.stackVec.2.2.2.1) inv read head.1 head.2.1 (by decide)
      (by rw [nextPc, endReg, last]; exact more) (pos.trans index) (by decide)
  refine ⟨_, trace, rfl, ⟨(held _ (by decide)).trans (st.trans top),
    (held _ (by decide)).trans (g.trans gp), (held _ (by decide)).trans (th.trans tp),
    (held _ (by decide)).trans cur, (held _ (by decide)).trans (object.trans obj),
    (held _ (by decide)).trans (error.trans err)⟩, (held _ (by decide)).trans (version.trans ver),
    advance, active, (held _ (by decide)).trans (endReg.trans last), ?_,
    (slot _ (by decide)).trans depth, (slot _ (by decide)).trans count,
    (slot _ (by decide)).trans policy, nextPc, alt, endAlt,
    readerIntact copy env.child reader vec preserve, header, item, copiedReads frame kept keep,
    canaryAfter copy exit.check kept keep, saved, exit.saved, ?_⟩
  · simp (disch := decide) only [References, slot]
    exact refs
  · exact fun off lo hi => (same off (by omega) hi).trans (exit.kept off lo hi)

end BtcLean.Impl.ISA.RV64.Eval.Payload
