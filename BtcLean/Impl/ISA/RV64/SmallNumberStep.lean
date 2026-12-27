import BtcLean.Impl.ISA.LoopBetween
import BtcLean.Impl.ISA.RV64.ProgramTools
import BtcLean.Impl.ISA.RV64.PushNumber
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun
import BtcLean.Impl.ISA.RV64.ScriptHashSteps
import BtcLean.Impl.ISA.RV64.SmallNumberReach

/-!
  # OP_1 on an empty stack of btcd's loop on RV64

  Checked claims:
  * OP_1 pushes the byte one, and the premises of the loop hold afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Ground Stage Items Pushed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap index : Word} {bytes : List UInt8} {step : State}
  {post : State → Prop} {depth pos ordinal count : Nat}

/-- The inputs and the two parts of the engine around the depth. -/
def Rimmed (I : Word → Prop) (vm x : Word) : Prop :=
  (I x ∨ Inner (vm + word 288) 8 x) ∨ Inner (vm + word 304) 24 x

/-- A range lies in itself. -/
theorem inner_all {o : Word} {k : Nat} (fits : o.toNat + k ≤ 2 ^ 64) : Span (Inner o k) o k := by
  refine ⟨fits, fun i hi => ?_⟩
  change (o + word i - o).toNat < k
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  omega

/-- What PushInt works on when the loop calls it. -/
def pushGround (p : Permissions) (H : GoHeap) (g : Word) (I : Word → Prop) (m : Memory)
    (vm main : Word) : Ground := ⟨p, H, g, Rimmed I vm, m, vm, main, 1003⟩

/-- The frame of the dispatcher. -/
theorem dispatchFrame (w : World p H I m old g vm pair main depth) (deep : 176 ≤ depth) :
    GoFrame p H ⟨dispatchBase old, depth - 176, 48⟩ g I m m ∧
      GoOwned p H ⟨dispatchBase old, depth - 176, 48⟩ I vm 440 m ∧
      GoOwned p H ⟨dispatchBase old, depth - 176, 48⟩ I main (24 * 1003) m := by
  have enough : 176 + (depth - 176) ≤ depth := by omega
  have eq : (⟨dispatchBase old, depth - 176, 48⟩ : StackArea) =
      StackArea.callee ⟨base old, depth, 392⟩ 176 (depth - 176) 48 := by
    rw [dispatch_below, StackArea.callee]
  rw [eq]
  exact ⟨w.frame.callee enough (show 48 ≤ 176 + 392 by decide) (by decide),
    w.engine.callee w.frame enough (show 48 ≤ 176 + 392 by decide),
    w.items.callee w.frame enough (show 48 ≤ 176 + 392 by decide)⟩

/-- The dispatcher's stage for PushInt. -/
theorem pushStage {n : Word} (w : World p H I m old g vm pair main depth)
    (deep : 176 ≤ depth) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (header : NewEngine.SliceAt m (vm + 288) main n 1003) (mode : readLE m (vm + 312) 1 = 0) :
    Stage (pushGround p H g I m vm main) ⟨dispatchBase old, depth - 176, 48⟩ m := by
  obtain ⟨f, own, rows⟩ := dispatchFrame w deep
  have low := Loop.owned_part own (off := 288) (k := 8) (by decide)
  have high := Loop.owned_part own (off := 304) (k := 24) (by decide)
  have count := Loop.owned_part own (off := 296) (k := 8) (by decide)
  have low_high : DisjointRead (vm + word 304) 24 (vm + word 288) 8 :=
    DisjointRead.atOffsets vm (dst := 304) (src := 288) (by decide)
  have count_low : DisjointRead (vm + word 296) 8 (vm + word 288) 8 :=
    DisjointRead.atOffsets vm (dst := 296) (src := 288) (by decide)
  have count_high : DisjointRead (vm + word 296) 8 (vm + word 304) 24 :=
    DisjointRead.atOffsets vm (dst := 296) (src := 304) (by decide)
  have rows_low : DisjointRead main (24 * 1003) (vm + word 288) 8 :=
    apart.field 288 8 (by decide)
  have rows_high : DisjointRead main (24 * 1003) (vm + word 304) 24 :=
    apart.field 304 24 (by decide)
  have two := (f.fix low).fix (more_inputs high low_high)
  have depth' := more_inputs (more_inputs count count_low) count_high
  have rows' := more_inputs (more_inputs rows rows_low) rows_high
  have fixed : Span (Rimmed I vm) (vm + word 288) 8 ∧ Span (Rimmed I vm) (vm + word 304) 24 :=
    ⟨(inner_all low.read.1).mono fun _ h => .inl (.inr h),
      (inner_all high.read.1).mono fun _ h => .inr h⟩
  have limit : readLE m (vm + 304) 8 = word 1003 := by
    have := header.2.2
    rwa [BitVec.add_assoc] at this
  have first : readLE m (vm + 288) 8 = main := by simpa using header.1
  exact ⟨two, aligned, own.read, fixed, ⟨first, limit, mode⟩,
    (by decide : 1003 ≤ 1003 ∧ 1003 < 2 ^ 31),
    depth', rows',
    apart.flip.storeField 296 8 (by decide)⟩

/-- The premises of PushInt after some steps of the loop. -/
theorem pushCode {J : Word → Prop} {heap : Memory}
    (h : PushCode ⟨p, H, g, I, m, vm, main, 1003⟩ lib) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : PushCode ⟨p, H, g, J, heap, vm, main, 1003⟩ lib where
  text := Linked.move h.text sub same
  jump := Linked.move h.jump sub same
  make := Linked.move h.make sub same
  type := ⟨h.type.1, h.type.2.1.mono sub, fun i hi =>
    (same _ (h.type.2.1.2 i hi)).trans (h.type.2.2 i hi)⟩
  barrier := ⟨h.barrier.1, h.barrier.2.1.mono sub,
    (Taproot.read_kept (P := I) same h.barrier.2.1).trans h.barrier.2.2⟩
  alloc := h.alloc

/-- OP_1 as the first opcode of a script pushes the byte one. -/
theorem oneStep (w : World p H I m old g vm pair main depth)
    (code : PushCode ⟨p, H, g, I, m, vm, main, 1003⟩ lib)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat 0 ordinal count step)
    (valid : ScriptIndex index) (small : bytes.length ≤ 10000) (inside : pos < bytes.length)
    (byte : bytes[pos] = 81) (room : H.charge 9 ≤ H.room m)
    (next : ∀ u, Advanced p H I m step.mem old g vm pair main ra data index bytes depth
        (pos + 1) cap.toNat 1 ordinal count (H.charge 9) 0 u → Served p lib post u) :
    Served p lib post step := by
  have env := w.wide script
  have script1 : ParseInput p (Wide H I old) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => Wide.input
  refine Served.block (PushReady.one (r := fun _ => g) ready valid env.held env.setup env.images
    env.parser script1 env.code env.dispatch env.table env.clear env.free env.frame env.array
    (by decide) small inside byte) ?_
  rintro h ⟨⟨pc, link, top, thread, self, arg⟩, at_⟩
  obtain ⟨frame1, grown1, w1⟩ := w.stepped at_.kept script
  have enough := w.deep
  have stage := pushStage w1 (by omega) aligned apart at_.header at_.fields.2.2.2.2.1
  have left := grown1.room
  have header := at_.header
  have count0 : readLE h.mem (vm + 296) 8 = word 0 := by
    have := header.2.1
    rwa [BitVec.add_assoc] at this
  refine pushInt (G := pushGround p H g I h.mem vm main) (d := depth - 176) (items := []) (n := 1)
    (pushCode code (fun _ mem => .inl (.inl mem)) frame1.same)
    ⟨pc, by rw [link]; decide, thread, top ▸ stage⟩ (by omega)
    ⟨count0, Nat.zero_le _, trivial, by simp⟩ (show 0 < 1003 by decide) self arg (by decide)
    (by change H.charge 9 ≤ H.room h.mem; omega) fun t back spent pushed => ?_
  dsimp only [pushGround] at spent pushed
  rw [top] at spent
  obtain ⟨J, x, fresh, bytes1, stacked⟩ := pushed
  have rooms : 8 + 16 ≤ 48 := by decide
  have kept : ∀ x, I x → t.mem x = h.mem x := fun x mem =>
    stage.still spent rooms x (.inl (.inl mem))
  have limit := stage.next spent rooms
  obtain ⟨f, own, rows⟩ := dispatchFrame w1 (by omega)
  have zero (x : Word) : x + word 0 = x := BitVec.add_zero x
  have saved : readLE t.mem (dispatchBase old) 8 = readLE h.mem (dispatchBase old) 8 := by
    have slot := f.slot (off := 0) (k := 8) (show 0 + 8 ≤ 48 by decide)
    have one := f.clear (off := 0) (k := 8) (l := 8) (n := 16) (.inr (by decide))
      (show 0 + 8 ≤ 48 by decide) (show 8 + 16 ≤ 48 by decide)
    have fits : 0 + 8 ≤ 48 := by decide
    have two := (own.frame f (off := 0) (l := 8) fits).flip.storeField 296 8 (by decide)
    have three := (rows.frame f (off := 0) (l := 8) fits).flip
    simp only [zero] at slot one two three
    refine spent.read slot fun r mem => ?_
    simp only [Handler.spots, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact one
    · exact two
    exact three
  have rest : ∀ x, H.Safe (dispatchBase old) h.mem x →
      0 + 48 ≤ (x - (dispatchBase old - word 0)).toNat → 8 ≤ (x - (vm + 296)).toNat →
      (∀ j, 0 ≤ j → j < 1003 → 24 ≤ (x - StackPush.slot main j).toNat) →
      t.mem x = h.mem x := by
    intro x safe a b c
    refine spent.kept x safe fun r mem => ?_
    simp only [Handler.spots, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rw [show dispatchBase old - word 0 = dispatchBase old from BitVec.sub_zero _] at a
      dsimp only
      rw [← BitVec.sub_sub]
      generalize x - dispatchBase old = y at a ⊢
      rw [BitVec.toNat_sub, word, BitVec.toNat_ofNat]
      omega
    · exact b
    dsimp only
    by_contra! low
    have := c ((x - main).toNat / 24) (Nat.zero_le _) (by omega)
    rw [StackPush.slot, ← BitVec.sub_sub] at this
    generalize x - main = y at low this
    rw [BitVec.toNat_sub, word, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨callers, -, -⟩ := callersKeptBelow w1 (reach := 0) (e := 0) (by omega) (by decide) apart
    kept saved rest
  have mapped := (w1.env.dispatch.after callers.around.2.2.2).1
  have back1 : t = ⟨btcdRV64DispatchOpcodeBase + 482, t.regs, t.mem⟩ := by
    rw [← link, ← back.1]
  rw [back1]
  refine Served.block (nilResult mapped env.dispatch.2.1) ?_
  rintro ⟨_, r, heap⟩ ⟨pc1, top1, thread1, nil, value, mem1⟩
  dsimp only at pc1 top1 thread1 nil value mem1
  subst pc1 mem1
  have base1 : readLE t.mem (vm + 288) 8 = main := by
    have := limit.frame.read limit.fixed.1
    exact this.trans limit.header.1
  have space1 : readLE t.mem (vm + 304) 8 = word 1003 := by
    have := limit.frame.read (limit.fixed.2.field 0 8 (by decide))
    simp only [zero] at this
    exact this.trans limit.header.2.1
  refine Served.block (handlerAdvanceBelow (reach := 0) (t := ⟨_, r, t.mem⟩) (h := h)
    (cost := H.charge 9) (e := 0) (same := 1) w (by omega) script at_ (by decide) apart
    (fun {r heap} _ mapped rsp saved access =>
      leaveNil mapped env.dispatch.2.1 rsp saved (by decide) access)
    (top1.trans (back.2.1.trans top)) (thread1.trans (back.2.2.trans thread)) ⟨nil, value⟩ kept
    spent.grown saved rest ⟨by simpa using base1, by simpa [BitVec.add_assoc] using stacked.1,
      by simpa [BitVec.add_assoc] using space1⟩) ?_
  rintro u ⟨mem, adv⟩
  exact next u { adv with
    after := { adv.after with charged := adv.after.charged.trans (uncharged count) } }

end BtcLean.Impl.ISA.RV64.ScriptHash
