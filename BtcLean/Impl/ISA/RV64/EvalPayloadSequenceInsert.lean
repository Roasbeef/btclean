import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceAdvance

/-!
  # A checked insertion at arbitrary RV64 interpreter depth

  Checked claims:
  * The loaded header determines whether the stack grows.
  * Either branch rejoins the same loop with the payload appended in order.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- A push counts occupied slots for the size limit and increments
only the opcode position maintained by this interpreter call. -/
theorem Position.insert
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400) (ok : s.regs 10 = 1)
    (opcode : readLE s.mem (sp + 204) 4 = word token.opcode.toNat)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) token.data)
    (fits : token.data.length ≤ cap) (small : items.length < 1000)
    (index : j ≤ items.length)
    (src : Source p live sp stop r m cursor rest)
    (parse : Script.Token.read op tail = some (token, rest))
    (member : token ∈ Script.Token.readAll program)
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length count token.data.length s) :
    let base := bias + coreRV64EvalScriptBase
    ∃ fresh capacity ptr t,
      Place p (retain live items buf cap) response base fn array fresh buf ptr
        items.length count capacity token.data.length s t ∧
      t.pc = nextPC base rest ∧ Position p live base sp guard canary stop r m
        (items ++ [(ptr, token.data)]) fresh capacity buf cap cursor t (j + 1) := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  have top : rs 2 = sp := h.regs.1.1
  have stack : rs 9 = r 10 := h.regs.1.2.2.2.1
  have version := h.regs.2.1
  have active := h.regs.2.2.2.1
  have ready := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have root : Span (withRegion live buf cap) (rs 9) 24 := by
    rw [stack]
    exact setup.copy.copy.stackVec.1.mono (fun _ hx => .inl hx)
  have reader := ready.2.2
  have check := h.stack.pos
  rcases h.stack.fits.eq_or_lt with full | room
  · subst count
    have layout := h.full setup small.le vec fits
    obtain ⟨fresh, ptr, step, path, slots, dataAlloc, _, atCheck, result⟩ :=
      fullPush layout ok version active (by simpa only [top] using opcode) parse pos bound
        (h.fullHeap setup rfl member runtime)
    obtain ⟨u, run, loc, held, flag, _, result⟩ := fullLimit layout path atCheck result
    rw [ite_eq_right small.ne] at loc
    have child : Span (withRegion live buf cap) (rs 2 + -112) 112 := by
      rw [top]
      exact setup.env.child.mono (fun _ hx => .inl hx)
    have added := result.appendItems h.stack.contents.1 ready.1 child root pos slots dataAlloc
    have store := installed (by simp) (by simp; omega)
      (by simpa only [List.length_append, List.length_cons, List.length_nil, stack]
            using result.stack) added reader
    have keep : Eval.Copy.Kept live sp (r 10) heap u.mem := by
      rw [← top, ← stack]
      exact fun _ _ span => result.kept _ _ (retainedSpan span)
    obtain ⟨t, tailRun, site, next⟩ :=
      advanceAt setup loc (h.regs.held held flag) (index.trans_lt small)
      ((held 21 (by decide)).trans h.version)
      (h.frame.insertAt setup.copy keep) store
      (by simpa only [top] using result.reader.1)
      ((Eval.Copy.slot keep setup.copy.reserved 208 (by decide)).trans h.cur) src
      (fun image ex span => run.mapped
          (path.mapped (h.images image ex span) ex (retainedSpan span)) ex.2)
    refine ⟨fresh, _, ptr, t, ⟨step, ?_, run.trans tailRun⟩, site, next⟩
    rw [ite_eq_left rfl]
    exact ⟨rfl, path⟩
  have layout := allowSpillsAt setup.copy (h.spare setup small.le room vec fits) reader top stack
  dsimp only at layout
  obtain ⟨alloc, bulk⟩ := h.spareHeap setup room member runtime
  obtain ⟨ptr, step, path, _, atCheck, result⟩ :=
    sparePush layout ok version active (by simpa only [top] using opcode) parse pos bound
      (by rw [top]; exact alloc.request) bulk
  obtain ⟨u, run, loc, held, flag, _, result⟩ := spareLimit layout path atCheck result
  rw [ite_eq_right small.ne] at loc
  rw [top] at path
  have frame := setup.copy.copy.frame
  have fresh := alloc.fresh (callerAligned setup.env.aligned) path
  have added := appendDuring result h.stack.contents.1 ready.1
    (frame.mono fun _ h => .inl h) root (by rw [stack]; exact setup.copy.copy.stackVec.2.2.2.2)
    pos ready.2.1 fresh
  have store := installed (by simp) (by simpa using room)
    (by simpa only [List.length_append, List.length_cons, List.length_nil, stack]
          using result.stack) added reader
  have keep : Eval.Copy.Kept live sp (r 10) heap u.mem := by
    rw [← stack]
    exact fun _ _ span low away => result.kept _ _ (duringSpan (retainedSpan span) low)
      (away.storeField 8 8 (by decide))
  obtain ⟨t, tailRun, site, next⟩ :=
    advanceAt setup loc (h.regs.held held flag) (index.trans_lt small)
      ((held 21 (by decide)).trans h.version)
    (h.frame.insertAt setup.copy keep) store
    (by simpa only [top] using result.reader.1)
    ((Eval.Copy.slot keep setup.copy.reserved 208 (by decide)).trans h.cur) src
      (fun image ex span => run.mapped
        (path.mapped (h.images image ex span) ex
          (duringSpan (retainedSpan span) (writableApart setup.copy.copy.write ex.2))) ex.2)
  refine ⟨array, _, ptr, t, ⟨step, ?_, run.trans tailRun⟩, site, next⟩
  simp only [ite_eq_right room.ne, top, true_and]
  exact ⟨setup.copy.copy.write, path⟩

/-- The linked push grows a full array or fills one spare slot. In both
cases the new item is separate from every earlier item and from the
reader, and the next cursor selects the continuation. -/
theorem Current.insert
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400) (ok : s.regs 10 = 1)
    (opcode : readLE s.mem (sp + 204) 4 = word token.opcode.toNat)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) token.data)
    (fits : token.data.length ≤ cap) (small : items.length < 1000)
    (src : Source p live sp stop r m cursor rest)
    (parse : Script.Token.read op tail = some (token, rest))
    (member : token ∈ Script.Token.readAll program)
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length count token.data.length s) :
    let base := bias + coreRV64EvalScriptBase
    ∃ fresh capacity ptr t,
      Place p (retain live items buf cap) response base fn array fresh buf ptr
        items.length count capacity token.data.length s t ∧
      t.pc = nextPC base rest ∧ Current p live base sp guard canary stop r m
        (items ++ [(ptr, token.data)]) fresh capacity buf cap cursor t := by
  obtain ⟨fresh, capacity, ptr, t, step, site, next⟩ := h.position.insert setup.context pc ok
    opcode vec fits small (le_refl _) src parse member pos bound runtime
  refine ⟨fresh, capacity, ptr, t, step, site, ?_, next.frame, next.stack, next.vector, next.cur,
    next.images, next.version⟩
  simpa using next.regs

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
