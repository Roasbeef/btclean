import BtcLean.Impl.ISA.GoFrameRaise
import BtcLean.Impl.ISA.RV64.ExecutePushVerdict
import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves
import BtcLean.Impl.ISA.RV64.ScriptHashFalse
import BtcLean.Impl.ISA.RV64.ScriptHashLast
import BtcLean.Impl.ISA.RV64.ScriptHashLock
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun
import BtcLean.Impl.ISA.RV64.ScriptHashThird
import BtcLean.Impl.ISA.RV64.ScriptHashTools

/-!
  # The verdict of a pay-to-script-hash spend on RV64

  After the redeem script, the engine pops the top item. Execute returns nil
  if and only if the item is true.

  Checked claims:
  * Every run from the end of the redeem script returns to the caller of
    Execute, and the error is nil exactly for a true item.
  * All inputs keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {old g vm pair main ra data cap sp : Word}
  {ptr icap : Word} {bytes item : List UInt8} {depth d : Nat} {t : State}

/-- The loop and Execute forward the error. -/
theorem exitRun (images : Images p I old m)
    (read : Span p.readable (base old) 296) (align : (base old).toNat % 8 = 0)
    (top : r 2 = base old + 256) (even : ra &&& ~~~1 = ra)
    (loop : readLE m (base old + 256) 8 = btcdRV64ExecuteBase + 60)
    (outer : readLE m (base old + 280) 8 = ra) :
    RunToRet (some p) ⟨btcdRV64ExecuteLoopBase + 60, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10) := by
  obtain ⟨_, ⟨pc, b, mem⟩, run, _, last, back, sp', g', same, tab, -⟩ :=
    leaveLoop images.loop.1 images.loop.2.1 top loop (by decide)
      (Spend.rvSlot read align (by decide) (by decide) (by decide))
  dsimp only at back sp' g' same tab
  subst pc mem
  rw [BitVec.add_assoc] at sp'
  obtain ⟨before, u, tail, decoded, finalStep, dest, rsp, tg, endMem, typ, -⟩ :=
    leaveWrapper images.wrapper.1 images.wrapper.2.1 sp' outer even
      (Spend.rvSlot read align (by decide) (by decide) (by decide))
  rw [BitVec.add_assoc, show (256 : Word) + 24 + 16 = 296 from rfl, caller] at rsp
  exact ⟨before, u, (run.tail last).trans tail, decoded, finalStep, dest, rsp, tg.trans g',
    endMem, typ.trans tab⟩

/-- The final check pops the top item. -/
theorem lastPop (w : World p H I m old g vm pair main depth) (tools : Tools p I m)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (h : Last p m old vm main ra ptr icap d item)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (mem : t.mem = m) (top : t.regs 2 = base old)
    (thread : t.regs 27 = g) :
    CheckedArrives p t
      (PoppedStack (finishedThird m vm) (base old) vm g d (Script.castToBool item)) := by
  obtain ⟨_, r, _⟩ := t
  dsimp only at pc mem top thread
  have mem := mem.symm
  subst pc mem
  have f := w.frame
  have frameRead := front (f.held.base f.held.read) (k := 296) (by dsimp only; omega)
  have frameWrite := front (f.held.base f.held.write) (k := 296) (by dsimp only; omega)
  have align : vm.toNat % 8 = 0 := w.env.held.engine.2.2.1
  have even : main.toNat % 8 = 0 := w.env.held.items.2.2.1
  have away {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (base old) 296 b k :=
    fun i hi => f.held.off_base (f.off _ (span.2 i hi)) (by dsimp only; omega)
  have outside {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => w.engine.apart _ (span.2 i hi)
  have gap : DisjointRead (base old) 296 vm 440 := fun i hi =>
    f.held.off_base (w.engine.off.2 i hi) (by dsimp only; omega)
  have slots : DisjointRead (base old) 296 main (24 * 1003) := fun i hi =>
    f.held.off_base (w.items.off.2 i hi) (by dsimp only; omega)
  have fd : 24 * d + 24 ≤ 24 * 1003 := by have := h.bound; omega
  have guard : DataAccess p.readable (g + 16) 8 := ⟨f.guard.1, f.guard.2.1⟩
  have room : (readLE m (g + 16) 8).toNat < (base old).toNat := by
    have := f.bound
    have := w.deep
    dsimp only at *
    omega
  have image {b : Word} {code : Array (BitVec 8)} (l : Linked p I m (b, code)) :
      Text.Mapped b code (finishedThird m vm) :=
    (finishedThird_framed m vm).mapped (outside l.2.1) l.2.2
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 296) :
      readLE (finishedThird m vm) (base old + off) n = readLE m (base old + off) n :=
    finishedThird_framed _ _ _ _ (by simpa using gap.flip.field off.toNat n fits)
  -- Step returns done to the loop.
  refine follow (thirdStep tools.step.2.2 tools.step.1 (outside tools.step.2.1) frameRead f.aligned
    w.engine.read w.engine.write align gap top h.calls.2.2.1 h.index h.size
    h.closing (by simpa using h.calls.1)) ?_
  rintro ⟨pc, a, out⟩ ⟨at_, stack, g1, same, done, nil, -⟩
  dsimp only at at_ stack g1 same done nil
  subst pc out
  -- The loop calls the check.
  have loop := w.env.images.loop
  refine follow (lastCheck ((finishedThird_framed m vm).mapped
    (outside (Around.span loop.2.2.1 loop.2.2.2)) loop.1)
    loop.2.1 frameRead f.aligned stack ((keep 288 8 (by decide)).trans h.calls.2.2.2.2) done nil) ?_
  rintro ⟨pc, b, out⟩ ⟨at_, link, stack, g2, receiver, last, same⟩
  dsimp only at at_ link stack g2 receiver last same
  subst pc out
  have thread2 : b 27 = g := g2.trans (g1.trans thread)
  have guard1 : readLE (finishedThird m vm) (g + 16) 8 = readLE m (g + 16) 8 :=
    finishedThird_framed _ _ _ _ (outside f.guard.2.2)
  have room1 : (readLE (finishedThird m vm) (g + 16) 8).toNat < (base old).toNat := by
    rwa [guard1]
  have field (off : Word) (n : Nat)
      (a : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
      (b : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat)
      (c : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 152).toNat)
      (e : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 168).toNat) :
      readLE (finishedThird m vm) (vm + off) n = readLE m (vm + off) n := by
    unfold finishedThird resetCounters
    exact ((DisjointRead.atOffsets vm e).read_store _ _).trans
      (((DisjointRead.atOffsets vm c).read_store _ _).trans
      (((DisjointRead.atOffsets vm a).read_store _ _).trans
        ((DisjointRead.atOffsets vm b).read_store _ _)))
  have three : readLE (finishedThird m vm) (vm + 152) 8 = 3 := by
    simp (disch := decide) only [finishedThird, DisjointRead.read_field, Scan.read_eight]
  have header : SliceAt (finishedThird m vm) (vm + 288) main (word (d + 1)) 1003 := by
    have h := h.header
    simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, field] at h ⊢
    exact h
  refine follow (thirdPop (sp := base old) h.bound (image tools.check) tools.check.1
    (away tools.check.2.1) frameWrite f.aligned stack (by rw [thread2]; exact guard)
    (by rw [thread2]; exact room1) w.engine.read align gap receiver last link three
    ((field _ _ (by decide) (by decide) (by decide) (by decide)).trans h.size)
    (h.closing.kept (field _ _ (by decide) (by decide) (by decide) (by decide))
      (field _ _ (by decide) (by decide) (by decide) (by decide))
      (field _ _ (by decide) (by decide) (by decide) (by decide)))
    ((field _ _ (by decide) (by decide) (by decide) (by decide)).trans h.tap)
    (by rw [field _ _ (by decide) (by decide) (by decide) (by decide)]; exact h.clean)
    (by simpa [BitVec.add_assoc] using header.2.1)) ?_
  intro v req
  rw [thread2] at req
  have slotGap : DisjointRead vm 440 (StackPush.slot main d) 24 := by
    simpa [StackPush.slot, word] using apart.field (24 * d) 24 fd
  obtain ⟨before, u, path, -, step, reply⟩ := req.stackTop (bytes := item)
    (h.bound.trans (by decide)) (image tools.pop) tools.pop.1
    (away tools.pop.2.1) (image tools.nip) tools.nip.1 (away tools.nip.2.1) frameWrite frameRead
    f.aligned guard (away f.guard.2.2) room1 w.engine.read align w.engine.write
    (by simpa [StackPush.slot, word] using w.items.read.field (24 * d) 24 fd)
    (by
      have := w.items.read.1
      have low : main.toNat + 24 * d < 2 ^ 64 := by omega
      have place : (StackPush.slot main d).toNat = main.toNat + 24 * d := by
        change (main + BitVec.ofNat 64 (24 * d)).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt low]
      omega) gap
    (by simpa [StackPush.slot, word] using slots.field (24 * d) 24 fd) header
    (capacity := icap) (buf := ptr) (by
      have h := h.top
      have same (off : Word) (fits : off.toNat + 8 ≤ 24) :
          readLE (finishedThird m vm) (StackPush.slot main d + off) 8 =
            readLE m (StackPush.slot main d + off) 8 :=
        finishedThird_framed _ _ _ _ (by simpa using slotGap.field off.toNat 8 fits)
      simp (disch := decide) only [SliceAt, same] at h ⊢
      exact h) h.read h.frame h.engine h.small
    (fun j hj => ((finishedThird_framed m vm).byte h.engine hj).trans (h.view j hj))
  exact ⟨u, path.tail step, reply⟩

/-- Every run from the end of the redeem script returns the verdict. -/
theorem finalRun (boxes : Boxes p lib H) (w : World p H I m old g vm pair main depth)
    (tools : Tools p I m) (script : ParseInput p I m old g data cap bytes)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (h : Last p m old vm main ra ptr icap d item)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (mem : t.mem = m) (top : t.regs 2 = base old)
    (thread : t.regs 27 = g) (room : H.charge 24 ≤ H.room m)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      (u.regs 10 == 0) = Script.castToBool item → (∀ x, I x → u.mem x = m x) →
      Served p lib post u) :
    Served p lib post t := by
  refine Served.block (lastPop w tools apart h pc mem top thread) ?_
  rintro ⟨pc, r, out⟩ ⟨at_, stack, g1, value, nil, -, same⟩
  dsimp only at at_ stack g1 value nil same
  subst pc out
  have held := w.wide script
  have gap := separate held.clear
  have first := finishedThird_framed m vm
  have calls : SavedCalls (finishedThird m vm) (base old) vm ra := by
    have keep (off : Word) (fits : off.toNat + 8 ≤ 296) :=
      first (base old + off) 8 (by simpa using gap.1.flip.field off.toNat 8 fits)
    simp (disch := decide) only [SavedCalls, keep]
    exact h.calls
  have saved := pushSaved calls (held.held.engine.preserved (fun _ _ _ _ => rfl) first)
    held.held.engine held.clear held.free d
  generalize stackPopMemory (finishedThird m vm) (base old) vm d = m1 at saved ⊢
  obtain ⟨⟨link, loop, outer⟩, -, kept⟩ := saved
  obtain ⟨frame, grown, w1⟩ := w.stepped kept script
  have f := frame.held
  have frameRead := front (f.base f.read) (k := 296) (by dsimp only; omega)
  have room1 : H.charge 24 ≤ H.room m1 := by have := grown.room; omega
  have tools1 := tools.after frame (J := I) fun _ => id
  by_cases yes : Script.castToBool item = true
  · rw [yes] at value
    obtain ⟨_, ⟨pc, a, out⟩, run, -, step, at_, stack2, g2, same, zero, -⟩ :=
      leaveTrue tools1.check.2.2 tools1.check.1 stack link (by decide)
        (Spend.rvSlot frameRead w.frame.aligned (by decide) (by decide) (by decide)) value nil
    dsimp only at at_ stack2 g2 same zero
    subst pc out
    rw [BitVec.add_assoc] at stack2
    obtain ⟨_, u, back, -, last, upc, usp, ug, umem, tab⟩ :=
      exitRun w1.env.images frameRead w.frame.aligned stack2 h.even loop outer
    refine .code ((run.tail step).trans (back.tail last))
      (next u upc usp (ug.trans (g2.trans g1)) ?_ fun x mem => umem ▸ frame.same x mem)
    rw [tab, zero, yes]
    rfl
  have no : Script.castToBool item = false := by simpa using yes
  rw [no] at value
  have high := frame.rebase.upward (k := 256) (by dsimp only; omega) (by decide)
  have low : base old + word 256 - word 48 = base old + 208 := by
    rw [show word 256 = 208 + word 48 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  refine falseRun (a := ⟨base old + word 256, depth + 256, 0⟩)
    (back := btcdRV64ExecuteLoopBase + 60) boxes
    (high.enter (d := depth + 256) (top := 0) le_rfl (Nat.zero_le _)) (by dsimp only; omega)
    tools1.check tools1.boxJump tools1.box tools1.error (stack.trans low.symm) g1 value nil
    (by dsimp only; rw [low]; exact link) (by decide) room1 fun t tpc tsp tg tab step => ?_
  have slot (off : Nat) (fits : off + 8 ≤ 136) :=
    frameKept (a := ⟨base old + word 256, depth + 256, 136⟩) high step (Nat.zero_le _) fits
  have wide := StackArea.Step.widen (a := ⟨base old + word 256, depth + 256, 136⟩) step high.held
    (Nat.zero_le _)
  have lower : StackArea.Step H ⟨base old, depth, 392⟩ (H.charge 24) m1 t.mem :=
    ⟨wide.grown, fun x safe off => wide.kept x
      (frame.rebase.raise_safe (k := 256) (by dsimp only; omega) safe off)
      ((frame.rebase.raise_off (k := 256) (by dsimp only; omega)).mpr off)⟩
  have frame2 := GoFrame.stepped frame.rebase lower
  have w2 := w1.after frame2 lower.grown (script.rebase frame.same fun _ => id)
  obtain ⟨pc, a, out⟩ := t
  dsimp only at tpc tsp tg tab step slot frame2 w2
  subst pc
  obtain ⟨_, u, back, -, last, upc, usp, ug, umem, same⟩ :=
    exitRun (r := a) w2.env.images frameRead w.frame.aligned tsp h.even
      ((by simpa [word] using slot 0 (by decide) : _ = _).trans loop)
      ((by simpa [word, BitVec.add_assoc] using slot 24 (by decide) : _ = _).trans outer)
  refine .code (back.tail last) (next u upc usp (ug.trans tg) ?_ fun x mem =>
    umem ▸ (frame2.same x mem).trans (frame.same x mem))
  rw [same, tab, no]
  rfl

end BtcLean.Impl.ISA.RV64.ScriptHash
