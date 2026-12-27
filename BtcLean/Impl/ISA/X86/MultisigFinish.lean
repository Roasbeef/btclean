import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.MultisigFinished
import BtcLean.Impl.ISA.X86.MultisigNeeds
import BtcLean.Impl.ISA.X86.MultisigPush
import BtcLean.Impl.ISA.X86.MultisigPushed

/-!
  # btcd's x86-64 opcodeCheckMultiSig pushes its answer and returns

  Checked claims:
  * From the end of the walk every run returns without an error. The new top
    item is true if and only if every signature has a key.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp ptr size : Word}
  {depth index cost fee hashFee checkFee left : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {script : List UInt8} {start first : Memory} {t : Taken} {l : Fields}
  {s : State}

/-- The two places that the push writes. -/
abbrev pushes (c : Call) : List (Word × Nat) :=
  [(c.vm + 296, 8), (StackPush.slot c.main c.below, 24)]

/-- The main stack as the append needs it. -/
theorem Paused.slots
    (h : Paused p H I sp depth c start first c.below (c.ops + c.keys.length) cost l s.mem)
    (env : Env p I c cur index flags script start C) :
    OpCheckSig.Items p H ⟨sp, depth, layout.top⟩ (Others I c) s.mem c.vm c.main c.below c.rows := by
  have f := h.frame
  have size := c.items_length
  have height := env.height
  obtain ⟨row, -⟩ := env.rows 0 c.dummy rfl
  rw [Nat.add_zero] at row
  have source {off : Nat} (own : Span I (c.vm + BitVec.ofNat 64 off) 8) (fits : off + 8 ≤ 440) :
      Source p H ⟨sp, depth, layout.top⟩ s.mem (c.vm + BitVec.ofNat 64 off) 8 :=
    seen_source f ⟨own.1, fun i hi => ⟨(env.engine.field off 8 fits).2 i hi, own.2 i hi⟩⟩
  have limit := env.fixed.2.1.field 0 8 (by decide)
  rw [show c.vm + 304 + BitVec.ofNat 64 0 = c.vm + BitVec.ofNat 64 304 from
    BitVec.add_zero _] at limit
  have table := env.fixed.1.field 288 8 (by decide)
  exact {
    table := ⟨source table (by decide), (f.read table).trans env.header.1⟩
    count := (h.lent _ (.head _)).narrow fun _ mem => mem.1
    limit := ⟨source limit (by decide), (f.read limit).trans env.header.2⟩
    room := by omega
    small := height.2
    slot := {
      read := row.mono fun _ h => h.1
      write := env.target
      safe := row.mono fun x h => f.safe x h.2
      off := row.mono fun x h => f.off x h.2
      apart := fun _ mem => mem.2 }
    apart := ((env.outside _ (.head _)).field 296 8 (Nat.le_of_ble_eq_true rfl)).flip }

/-- The item is ready. The opcode stores it and returns. -/
theorem Paused.push
    (h : Paused p H I sp depth c start first c.below (c.ops + c.keys.length) cost l s.mem)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (canonical : c.back.toNat < 2 ^ 47)
    (known : (592, 8, c.back) ∈ l) (run : Runs (here + 3815) sp c.thread s)
    (r0 : s.regs 0 = c.vm) (r1 : s.regs 1 = size) (r2 : s.regs 2 = ptr) :
    CheckedArrives p s fun u =>
      (Runs c.back (sp + word 600) c.thread u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0) ∧
      Stage p H layout (written c) sp c.thread depth (Others I c) start first [] cost u.mem ∧
      GoEffect p writerAssert H sp (pushes c) 0 s.mem u.mem ∧
      readLE u.mem (c.vm + 296) 8 = word (c.below + 1) ∧
      readLE u.mem (c.vm + 376) 8 = word (c.ops + c.keys.length) ∧
      SliceAt u.mem (StackPush.slot c.main c.below) ptr size size := by
  have items := h.slots env
  have f := h.frame
  have away {q : Word × Nat} (mem : q ∈ [(c.vm, 440), (btcdAMD64OpCheckMultiSigBase,
      btcdAMD64OpCheckMultiSig.size), (btcdAMD64Barrier, 4), (c.thread + 16, 8)]) :=
    env.outside q mem
  have stage := (h.stage.widen (qs := written c) fun _ mem => .tail _ mem).narrow
    (J := Others I c) (fun _ mem => mem.1)
    (rest_span f.guard.2.2 (away (.tail _ (.tail _ (.tail _ (.head _))))))
  have flag := needs.flag
  have barrier := rest_span (flag.barrier.mono fun _ h => h.2) (away (.tail _ (.tail _ (.head _))))
  refine arrives_mono (append stage known (needs.code.rest (away (.tail _ (.head _)))) needs.user
    canonical ⟨⟨barrier.1, fun i hi => ⟨(flag.barrier.2 i hi).1, barrier.2 i hi⟩⟩, flag.off⟩ run r0
    r1 r2 items h.items ⟨.tail _ (.head _), .head _⟩)
    fun u ⟨run, stage, e, count, slice⟩ => ⟨run, stage, e, count, ?_, slice⟩
  refine (e.read (h.lent _ (.tail _ (.head _))).safe fun q mem => ?_).trans h.count
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact Segwit.gap_disjoint (sp := c.vm) (b := 296) (k := 8) (c := 376) (n := 8) (by decide)
      (by decide) (by decide)
  exact (away (.head _)).field 376 8 (Nat.le_of_ble_eq_true rfl)

/-- From the end of the walk to the return. -/
theorem Finished.push (at_ : Finished p H I sp depth c flags start first t cost left s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (canonical : c.back.toNat < 2 ^ 47)
    (room : cost + H.charge 1 ≤ H.room first) :
    Served p lib (Pushed p H I sp depth c start first (left == 0) (cost + H.charge 1)) s := by
  obtain ⟨run, engine, rest, few, h⟩ := at_
  have h := h.paused
  have counts := env.counts
  have user := needs.user
  by_cases none : left = 0
  · subst none
    refine .block (askOne h.stage.kept needs.code user needs.deep run) fun u ⟨enters, u0⟩ => ?_
    obtain ⟨d, fits, makes⟩ := needs.makes
    have used := h.grown.room
    refine h.stage.kept.make (k := .one) makes enters needs.create fits (of_decide_eq_true rfl)
      (needs.types _ (.tail _ (.head _))) u0 (by change 0 + H.charge 1 ≤ _; omega)
      (of_decide_eq_true rfl) (by decide) fun v run k own fresh => ?_
    refine .block (storeOne (vm := c.vm) k (by simp) needs.code user run own fresh.toNew)
      fun w ⟨⟨run, w0, w1, w2⟩, stored, own, k⟩ => ?_
    have h2 := h.turn k
    have items := h.slots env
    refine .block (h2.push env needs canonical (by simp) run w0 w1 w2)
      fun x ⟨⟨run, nil⟩, stage, e, count, ops, slice⟩ => .done ⟨run, nil,
        stage.weaken (by change _ + (0 + H.charge 1) ≤ _; omega), count, ops, v.regs 0, slice,
        (New.of_owned own (fresh.toNew.before h.grown).free).after e.grown, fun i hi => ?_⟩
    refine (e.kept _ (own.safe.2 i hi) fun r mem => ?_).trans (stored i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (items.count.miss fresh.free).flip i hi
    exact (items.slot.miss fresh.free).flip i hi
  rw [ite_eq_right none] at run
  refine .block (takeNil h.stage.kept needs.code run engine rest none (by omega)
    (env.flags_now user h.frame)) fun u ⟨⟨run, u0, u1, u2⟩, same⟩ => ?_
  rw [← same] at h
  refine .block (h.push env needs canonical (by simp) run u0 u1 u2)
    fun x ⟨⟨run, nil⟩, stage, _, count, ops, slice⟩ => .done ?_
  rw [show (left == 0) = false from beq_eq_false_iff_ne.mpr none]
  exact ⟨run, nil, stage.weaken (Nat.le_add_right _ _), count, ops, slice⟩

end BtcLean.Impl.ISA.X86.Multisig
