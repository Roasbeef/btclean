import BtcLean.Impl.ISA.RV64.EvalCopySite
import BtcLean.Impl.ISA.RV64.EvalPayloadInsert
import BtcLean.Impl.ISA.RV64.EvalPayloadResult

/-!
  # Returning from the first RV64 stack copy with a live reader

  The helper restores the interpreter's saved registers, including
  its stack address, script end and status pointer. The frame above
  the reader vector has been protected throughout both calls.

  Checked claims:
  * The two nested returns preserve the interpreter and delete entries.
  * The final cursor, reader allocation, guard and all saved words
    at cleanup follow from the two calls.
  * The interpreter returns true and the copied stack bytes remain live.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop ptr buf fresh : Word} {n k : Nat}
  {r rs : Nat → Word} {m heap mem out : Memory} {s t : State} {token : Script.Token}

/-- The reader and the interpreter refer to the same linked sized delete. -/
theorem deleteAt (bias : Word) :
    GetOp.deletePC (bias + coreRV64EvalScriptBase + 0xa50a) =
      bias + coreRV64EvalScriptBase + 0x20e1ae := by
  rw [releaseTarget, GetOp.deletePC, BitVec.add_assoc]
  change bias + coreRV64GetOpBase - coreRV64GetOpBase + coreRV64SizedDeleteBase = _
  rw [BitVec.add_sub_cancel]

/-- The alignment of the nested call implies alignment of the
interpreter's own stack when freeing the reader. -/
theorem callerAligned (aligned : (sp + -112).toNat % 16 = 0) : sp.toNat % 16 = 0 := by
  rw [BitVec.toNat_add] at aligned
  change (sp.toNat + 18446744073709551504) % 2 ^ 64 % 16 = 0 at aligned
  omega

/-- Reading and inserting preserve the guard of an interpreter
with any initial stack header. -/
theorem canaryAt (env : Eval.Copy.Site p live m r base sp guard canary)
    (check : Canary p heap base sp guard canary r)
    (reader : Kept live sp heap mem)
    (copy : Eval.Copy.Kept live sp (r 10) mem out) :
    Canary p out base sp guard canary r := by
  obtain ⟨read, value, gap, sep, valid, key, outside, away⟩ := check
  have low := env.copy.cell.2.2
  rw [BitVec.add_assoc] at low
  have cell := (copy _ _ env.cell low env.reserved.cell).trans (reader.external env.cell low gap)
  have guardLive := env.copy.key.1
  have clear := env.copy.key.2.2.2.1
  have safe := env.copy.key.2.2.2.2
  have same := (copy _ _ guardLive clear safe).trans (reader.external guardLive clear outside)
  exact ⟨read, cell.trans value, gap, sep, valid, same.trans key, outside, away⟩

/-- The reader and copy each preserve both words needed for the
interpreter's guard comparison. -/
theorem canaryAfter (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (check : Canary p heap base sp guard canary r)
    (reader : Kept live sp heap mem)
    (copy : Eval.Copy.Kept live sp (r 10) mem out) :
    Canary p out base sp guard canary r :=
  canaryAt env.site check reader copy

/-- A single successful push returns to the original caller with the
copied payload and the specified external effects. -/
def Success (live : Word → Prop) (r : Nat → Word) (sp fresh ptr : Word)
    (bytes : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ Result live r sp fresh ptr bytes m t.mem

/-- At the actual copy return, the interpreter can check the final
stack, release the original reader buffer, and return true with
the token's bytes still in its one stack element. -/
theorem resume
    (env : Inputs p live m base sp guard data k)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (text : Text.Mapped base coreRV64EvalScript m)
    (del : GetOp.deletePC (base + 0xa50a) = base + 0x20e1ae)
    (endAt : data + word token.byteSize = stop)
    (first : Allocated p live response base sp buf token.data.length ⟨base, r, m⟩ s)
    (ready : Ready p live base sp guard canary data stop buf token r m s)
    (calls : Insertion p live response base fn sp buf fresh ptr token.data.length s t)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf token.data.length) fresh)
      p.readable p.writable 0 0 ptr token.data.length)
    (filled : StackCopy.Filled (withBuffer live buf token.data.length) s.regs
      (sp + -112) fresh ptr s.mem token.data t)
    (runtime : Releases p (retained live sp fresh ptr token.data.length) response
      base sp buf token.data.length t) :
    ∃ back, ViaDelete p (retained live sp fresh ptr token.data.length) response base sp
        buf token.data.length t back ∧
      Returns p back (Success live r sp fresh ptr token.data m) := by
  obtain ⟨_, link, ⟨top, gp, tp, stack, _, err⟩, dst, _, src, _, _, _, last,
    depth, _, cursor, _, reader, vec, args, prior, saved, frame, exit, kept, _⟩ := ready
  obtain ⟨pc, regs, after⟩ := t
  obtain ⟨addr, restored, header, item, preserve⟩ := filled
  dsimp only at addr restored header item preserve
  rw [link] at addr
  subst pc
  rw [dst] at header preserve
  have keep : Eval.Copy.Kept live sp (r 10) s.mem after :=
    fun a n span => preserve a n (span.mono (fun _ h => .inl h))
  have slot := Eval.Copy.slot keep copy.reserved
  obtain ⟨_, st, g, th, _, stk, _, error, _, _, _, _, _, _, _, endReg⟩ := restored
  have endPtr := ((slot 208 (by decide)).trans cursor).trans
    (endAt.trans (endReg.trans last).symm)
  have balanced := (slot 96 (by decide)).trans depth
  have cur := stk.trans stack
  have head : Output.Header after (regs 9) fresh (fresh + 24) (fresh + 24) := cur.symm ▸ header
  rw [src] at vec
  have cap := vec.1.2.2
  rw [BitVec.add_assoc] at cap
  obtain ⟨inv, read⟩ := Eval.Copy.inverse copy args keep
  unfold Allocated at first
  have image := calls.mapped (first.mapped text exit.exec copy.reserved.image)
    exit.exec copy.reserved.image
  obtain ⟨span, mapped, ex⟩ := env.release
  rw [del] at span mapped ex
  have destroy := calls.mapped (first.mapped mapped ex span) ex span
  have same (off : Word) (lo : 336 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :
      readLE after (sp + off) 8 = readLE prior (sp + off) 8 :=
    (slot off hi).trans (kept.slot env.caller off hi (by omega) (by omega))
  have cell := copy.copy.cell.2.2
  rw [BitVec.add_assoc] at cell
  have code := writableApart copy.copy.write exit.exec.2
  obtain ⟨back, release, before, final, trace, ret, step, pc, abi, ok, stable⟩ :=
    returns_push exit image (retainPrior fresh ptr token.data.length copy.reserved.image code)
      destroy ex (callerAligned env.aligned) (retainPrior _ _ _ env.caller (belowReader _))
      (canaryAfter copy exit.check kept keep) (retainPrior _ _ _ copy.cell cell)
      (retainPrior _ _ _ env.key copy.copy.key.2.2.2.1) same
      (st.trans top) (g.trans gp) (th.trans tp)
      (error.trans err) (by rw [cur]; exact copy.copy.stackVec.2.1)
      (by rw [cur]; exact copy.copy.stackVec.2.2.2.1) inv read head.1 head.2.1 endPtr balanced
      ((slot 312 (by decide)).trans vec.1.1) reader.1.1 ((slot 328 (by decide)).trans cap) runtime
  exact ⟨back, release, before, final, trace, ret, step, pc, abi, ok,
    resultAfter copy frame kept keep header item reader alloc storage stable⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
