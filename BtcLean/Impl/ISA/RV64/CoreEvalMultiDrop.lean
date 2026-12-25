import BtcLean.Impl.ISA.RV64.CoreDelete
import BtcLean.Impl.ISA.RV64.CoreEvalMultiDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiMiddle
import BtcLean.Impl.ISA.RV64.CorePush

/-!
  # The removal of the signatures from the script code on RV64

  Checked claims:
  * One round serializes a signature as a push and removes it from the
    copied script code with FindAndDelete.
  * `dropLoop`: the loop removes all signatures in the order of the
    reference. For witness version 0 it changes nothing.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script (SigVersion SpendContext findAndDelete pushEncoding)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {cell data old out table tx cache d : Word} {E : EvalCall}
  {mine more rest : List (Word × Nat)} {k j n i c cap room outCap a e l : Nat}
  {code last pat : List UInt8} {rows : List StackRow} {u : State} {post : State → Prop}
  {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {spill : List (Word × Nat × Word)}

/-- The slots that the loop changes. -/
def dropSlots : List (Word × Nat) := [(896#64, 64), (18446744073709485840#64, 65776)]

/-- The registers of the loop survive a call. -/
theorem dropCalled {g : Nat → Word} {pc : Word} {v : State} (h : Regs (dropLive E e l) g)
    (site : CallSite E.sp g pc v) : Regs (dropLive E e l) v.regs :=
  h.called [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 25, 26, 27] rfl (by decide) (dropLive_all h).1
    site

/-- The state at the end of a round. -/
private def Dropping {p : Permissions} (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (first : Memory) (E : EvalCall) (spill : List (Word × Nat × Word))
    (k e l : Nat) (out : Word) (count : Nat) (code : List UInt8) : Prop :=
  ∀ v d c, v.pc = evalEntry + 10708 → Regs (dropLive E e l) v.regs → v.regs 14 = out →
    v.regs 15 = word (24 * count) → Middle H S first E spill k d c code [] v.mem →
    Served p lib post v

/-- A part of the stack below the body is apart from the slots that the
code needs. -/
private theorem below {o : Word} {n : Nat} (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ dropSlots,
    SlotsApart o z) (fit : (o - 18446744073709485840#64).toNat + n ≤ 65776) :
    ∀ z ∈ slotsOf spill, Apart (E.sp + o, n) (E.sp + z.1, z.2) := by
  rintro ⟨x, i⟩ mem
  have gap : SlotsApart (18446744073709485840#64, 65776) (x, i) :=
    clear (x, i) mem (18446744073709485840#64, 65776) (List.mem_cons_of_mem _ List.mem_cons_self)
  have part : ISA.Part (E.sp + o, n) (E.sp + 18446744073709485840#64, 65776) := .offsets fit
  exact gap.spots.mono part

/-- After a use of the pushed signature its block is freed. -/
private theorem dropGive
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ dropSlots, SlotsApart o z)
    (mid : Middle H S first E spill k data cap code (scriptBlocks d c) u.mem)
    (pushed : HeapScript u.mem (E.sp + 928#64) d c pat) (short : pat.length < 2 ^ 30)
    (pc : u.pc = evalEntry + 10964) (live : Regs (dropLive E e l) u.regs)
    (next : Dropping H lib post S first E spill k e l out rows.length code) :
    Served p lib post u := by
  have fixed := ph.fixed
  have count {v : State} {o : Word} (at_ : o = 10974 ∨ o = 11002) (pc : v.pc = evalEntry + o)
      (live : Regs (dropLive E e l) v.regs)
      (mid : Middle H S first E spill k data cap code [] v.mem) : Served p lib post v := by
    obtain ⟨head, end_⟩ := ph.header mid.keeps
    obtain ⟨pc0, r, m0⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, pc, mem, live, r14, r15⟩ := dropCount (ph.linked mid.work) live at_ ph.readVec
      fixed.vecEven head end_
    exact .code path (next t data cap pc live r14 r15 (mem ▸ mid))
  have field := pushed.field
  rw [BitVec.add_assoc] at field
  have form := pushed.form
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, mem, live, state⟩ := dropFree (data := d) (ph.linked mid.work) ph.area live field
    (fun none => by
      rcases form with ⟨le, -⟩ | ⟨some, -⟩
      · exact le
      · omega) short
    (fun some => by
      rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · exact absurd none some
      · exact block.ptr)
  by_cases none : c = 0
  · rw [ite_eq_left none] at state
    subst none
    exact .code path (count (.inl rfl) state live (mem ▸ mid))
  rw [ite_eq_right none] at state
  obtain ⟨pc1, link, block⟩ := state
  rw [← mem] at mid
  have blocks : scriptBlocks d c = [(d, c)] := ite_eq_right none
  rw [blocks] at mid
  have work1 := mid.work.perm (rest := (d, c) :: (scriptBlocks data cap ++ [])) List.perm_middle
  have call : Calling E.sp t.regs t.mem HeapService.free.base (evalEntry + 11002) t :=
    ⟨pc1, rfl, link, (dropLive_all live).1, fun _ _ => rfl⟩
  refine .code path (giveBack ph.ses fixed.frame (by decide) call (by decide)
    work1 (rs := [callRange E.sp, (d, c)]) .start ⟨callRange E.sp, by simp, .refl⟩
      ⟨(d, c), by simp, .refl⟩ block fun v site effect work2 _ => ?_)
  refine count (.inr rfl) site.pc (dropCalled live site)
    (mid.step fixed effect.keeps (fun r mem => ?_) (fun r mem => ?_) (fun r mem => ?_) work2)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
  · exact .inr ⟨(d, c), by simp, .refl⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩
  · exact (work1.away _ List.mem_cons_self).mono_right (fixed.frame.slot _ _ (by decide))
  · exact SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (896#64, 32)) (by decide)
  · exact fun z own => (work1.away _ List.mem_cons_self).mono_right
      ((E.slot z.1 z.2 (mid.fit z own)).trans fixed.frame.inside)
  · exact below clear (by decide)

/-- The stack of the push function, seen from the body. -/
private theorem pushLow (E : EvalCall) :
    E.sp - 128#64 - BitVec.ofNat 64 4224 = E.sp + 18446744073709547264#64 := by bv_omega

/-- The stack of the deletion, seen from the body. -/
private theorem deleteLow (E : EvalCall) :
    E.sp - 224#64 - BitVec.ofNat 64 4096 = E.sp + 18446744073709547296#64 := by bv_omega

/-- The pushed signature is removed from the script code. -/
private theorem dropErase
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ dropSlots, SlotsApart o z)
    (mid : Middle H S first E spill (k + 18) data cap code (scriptBlocks d c) u.mem)
    (pushed : HeapScript u.mem (E.sp + 928#64) d c pat) (short : pat.length < 2 ^ 30)
    (some : 0 < pat.length) (limit : slack code.length ≤ heapLimit)
    (pc : u.pc = evalEntry + 10956) (ret : u.regs 10 = E.sp + 928#64)
    (live : Regs (dropLive E e l) u.regs)
    (next : Dropping H lib post S first E spill k e l out rows.length (findAndDelete code pat)) :
    Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := ph.area
  have split : E.sp - 224#64 + 224#64 = E.sp := BitVec.sub_add_cancel E.sp _
  have inner : StackFrame S 4096 224 (E.sp - 224#64) :=
    fixed.frame.callee split.symm (by decide) (by decide) (by decide)
  have object : ISA.Part (E.sp + 896#64, 32) S := fixed.frame.slot 896#64 32 (by decide)
  have object2 : ISA.Part (E.sp + 928#64, 32) S := fixed.frame.slot 928#64 32 (by decide)
  have low : deleteRange (E.sp - 224#64) = (E.sp + 18446744073709547296#64, 4320) := by
    rw [deleteRange, deleteLow]
  have far : Apart (E.sp + 18446744073709547296#64, 4320) (E.sp + 896#64, 32) :=
    SlotsApart.spots (r := (18446744073709547296#64, 4320)) (s := (896#64, 32)) (by decide)
  have far2 : Apart (E.sp + 18446744073709547296#64, 4320) (E.sp + 928#64, 32) :=
    SlotsApart.spots (r := (18446744073709547296#64, 4320)) (s := (928#64, 32)) (by decide)
  have both : Apart (E.sp + 896#64, 32) (E.sp + 928#64, 32) :=
    SlotsApart.spots (r := (896#64, 32)) (s := (928#64, 32)) (by decide)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, live, pc, link, one, two, mem⟩ := dropDelete (ph.linked mid.work) live
  have call : Calling (E.sp - 224#64 + 224#64) t.regs t.mem delete (evalEntry + 10964) t :=
    ⟨pc, rfl, link, (dropLive_all live).1.trans split.symm, fun _ _ => rfl⟩
  rw [← mem] at mid pushed
  have blocks : ∀ b ∈ scriptBlocks d c, b ∈ scriptBlocks data cap ++ scriptBlocks d c :=
    fun b mem => List.mem_append_right _ mem
  have cases_ (r : Word × Nat) (mem : r ∈ deleteRanges (E.sp - 224#64) (E.sp + 896#64) data cap) :
      r = (E.sp + 18446744073709547296#64, 4320) ∨ r = (E.sp + 896#64, 32) ∨
        r ∈ scriptBlocks data cap := by
    rw [deleteRanges, low] at mem
    simpa only [List.mem_cons] using mem
  refine .code path (deletePattern ses inner call (by decide) mid.work mid.script object
    (by rw [low]; exact far) (room'.even _ _ (by decide)) pushed object2 (by rw [low]; exact far2)
    (room'.even _ _ (by decide)) (fun b mem => mem) some short limit one (two.trans ret)
    fun v d' c' site ext => ?_)
  rw [split] at site
  have apart := mid.work.apart
  have mid4 : Middle H S first E spill k d' c' (findAndDelete code pat) (scriptBlocks d c)
      v.mem := by
    refine ⟨ext.work, mid.work.beyond mid.keeps ext.trail.keeps fun r mem => ?_, ext.script,
      mid.kept fixed ext.trail.keeps fun r mem => ?_, mid.fit⟩
    · rcases cases_ r mem with rfl | rfl | mem
      · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩
      · exact .inl ⟨(E.sp + 896#64, 64), by simp [midRanges, midSlots, spots], .offsets (by decide)⟩
      · exact .inr ⟨r, List.mem_append_left _ mem, .refl⟩
    · rcases cases_ r mem with rfl | rfl | mem
      · exact below clear (by decide)
      · exact fun z own => ((clear z own _ List.mem_cons_self).spots).mono
          (.offsets (by decide))
      · exact fun z own => (mid.work.away r (List.mem_append_left _ mem)).mono_right
          ((E.slot z.1 z.2 (mid.fit z own)).trans fixed.frame.inside)
  have pushed4 := script_keeps mid.work pushed object2 blocks ext.trail.keeps
    (fun r mem => by
      rcases cases_ r mem with rfl | rfl | mem
      · exact far2
      · exact both
      · exact (mid.work.away r (List.mem_append_left _ mem)).mono_right object2)
    (fun r mem b own => by
      rcases cases_ r mem with rfl | rfl | mem
      · exact ((mid.work.away b (blocks b own)).mono_right (low ▸ inner.inside)).symm
      · exact ((mid.work.away b (blocks b own)).mono_right object).symm
      · exact (List.pairwise_append.mp apart).2.2 r mem b own)
  exact dropGive ph clear mid4 pushed4 short site.pc (dropCalled live site) next

/-- The serialized push is short and not empty. -/
private theorem pushSize (bytes : List UInt8) (small : bytes.length ≤ 520) :
    0 < (pushEncoding bytes).length ∧ (pushEncoding bytes).length < 2 ^ 30 := by
  unfold pushEncoding
  grind

/-- One signature is removed from the script code. -/
private theorem dropOne
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ dropSlots, SlotsApart o z) (zero : E.version = 0)
    (mid : Middle H S first E spill (k + 19) data cap code [] u.mem)
    (limit : slack code.length ≤ heapLimit) (pc : u.pc = evalEntry + 10672)
    (live : Regs (dropLive E e l) u.regs) (r14 : u.regs 14 = out)
    (r15 : u.regs 15 = word (24 * rows.length)) (pos : 0 < e) (le : e ≤ rows.length)
    (next : Dropping H lib post S first E spill k e l out rows.length
      (findAndDelete code (pushEncoding (rows[rows.length - e]'(by omega)).bytes))) :
    Served p lib post u := by
  have fixed := ph.fixed
  have room' := ph.area
  have few := le_trans ph.stage.stack.fits ph.stage.stack.small
  have lt : rows.length - e < rows.length := by omega
  have small := ph.stage.short _ (List.getElem_mem lt)
  have split : E.sp - 128#64 + 128#64 = E.sp := BitVec.sub_add_cancel E.sp _
  have inner : StackFrame S 4224 128 (E.sp - 128#64) :=
    fixed.frame.callee split.symm (by decide) (by decide) (by decide)
  have object2 : ISA.Part (E.sp + 928#64, 32) S := fixed.frame.slot 928#64 32 (by decide)
  have far : Apart (E.sp + 18446744073709547264#64, 4352) (E.sp + 896#64, 32) :=
    SlotsApart.spots (r := (18446744073709547264#64, 4352)) (s := (896#64, 32)) (by decide)
  have far2 : Apart (E.sp + 18446744073709547264#64, 4352) (E.sp + 928#64, 32) :=
    SlotsApart.spots (r := (18446744073709547264#64, 4352)) (s := (928#64, 32)) (by decide)
  have both : Apart (E.sp + 928#64, 32) (E.sp + 896#64, 32) :=
    SlotsApart.spots (r := (928#64, 32)) (s := (896#64, 32)) (by decide)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, live, state⟩ := dropHead (ph.linked mid.work) room' live r14 r15 pos le
    (by omega)
  rw [ite_eq_left zero] at state
  obtain ⟨pc, link, one, two, keep, field⟩ := state
  have mid1 := mid.stores fixed keep (by decide) (by decide) (by decide)
    (List.forall_mem_singleton.mpr fun z own => ((clear z own _ List.mem_cons_self).spots).mono
      (.offsets (by decide)))
  have empty : HeapScript t.mem (E.sp + 928#64) (E.sp + 928#64) 0 [] := by
    refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
    rw [BitVec.add_assoc]
    exact field
  have call : Calling (E.sp - 128#64 + 128#64) t.regs t.mem push (evalEntry + 10956) t :=
    ⟨pc, rfl, link, (dropLive_all live).1.trans split.symm, fun _ _ => rfl⟩
  refine .code path (pushSignature ph.ses inner call (by decide) mid1.work
    (room'.even _ _ (by decide)) object2 (by rw [pushLow]; exact far2) empty (ph.operand lt)
    (by omega) one two fun v d c site ret ext => ?_)
  rw [split] at site
  have cases_ (r : Word × Nat) (mem : r ∈ CoreSpend.pushRanges (E.sp - 128#64) (E.sp + 928#64)) :
      r = (E.sp + 18446744073709547264#64, 4352) ∨ r = (E.sp + 928#64, 32) := by
    rw [CoreSpend.pushRanges, pushLow] at mem
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem
  have mid2 : Middle H S first E spill (k + 18) data cap code (scriptBlocks d c) v.mem := by
    refine mid1.step fixed ext.trail.keeps (fun r mem => ?_) (fun r mem => ?_) (fun r mem => ?_)
      (ext.work.perm (by simpa using List.perm_append_comm))
    · rcases cases_ r mem with rfl | rfl
      · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩
      · exact .inl ⟨(E.sp + 896#64, 64), by simp [midRanges, midSlots, spots], .offsets (by decide)⟩
    · rcases cases_ r mem with rfl | rfl
      · exact far
      · exact both
    · rcases cases_ r mem with rfl | rfl
      · exact below clear (by decide)
      · exact fun z own => ((clear z own _ List.mem_cons_self).spots).mono
          (.offsets (by decide))
  have sized := pushSize _ small
  exact dropErase ph clear mid2 ext.script sized.2 sized.1 limit site.pc ret (dropCalled live site) next

/-- The script code after the removal of one signature. -/
def stripped (version : SigVersion) (code sig : List UInt8) : List UInt8 :=
  if version = .base then findAndDelete code (pushEncoding sig) else code

/-- One round of the loop. -/
private theorem dropRound
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ dropSlots, SlotsApart o z)
    (mid : Middle H S first E spill (k + 19) data cap code [] u.mem)
    (limit : slack code.length ≤ heapLimit) (pc : u.pc = evalEntry + 10672)
    (live : Regs (dropLive E e l) u.regs) (r14 : u.regs 14 = out)
    (r15 : u.regs 15 = word (24 * rows.length)) (pos : 0 < e) (le : e ≤ rows.length)
    (next : Dropping H lib post S first E spill k e l out rows.length
      (stripped version code (rows[rows.length - e]'(by omega)).bytes)) :
    Served p lib post u := by
  have arg := spend.versionArg
  rcases spend.ecdsa with rfl | rfl
  · exact dropOne ph clear arg mid limit pc live r14 r15 pos le next
  · have few := le_trans ph.stage.stack.fits ph.stage.stack.small
    have other : E.version ≠ 0 := by rw [arg]; decide
    obtain ⟨pc0, r, m0⟩ := u
    dsimp only at *
    subst pc
    obtain ⟨t, path, live, state⟩ := dropHead (ph.linked mid.work) ph.area live r14 r15 pos le
      (by omega)
    rw [ite_eq_right other] at state
    obtain ⟨pc, mem, r14, r15⟩ := state
    exact .code path (next t data cap pc live r14 r15 (mem ▸ mid.fewer))

/-- The loop removes the signatures from the first one on. -/
theorem dropLoop
    (ph : Phase p H lib S base start cell E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (clear : ∀ z ∈ slotsOf spill, ∀ o ∈ dropSlots, SlotsApart o z) :
    ∀ (sigs : List (List UInt8)) {e k : Nat} {data : Word} {cap : Nat} {code : List UInt8}
      {u : State}, sigs ≠ [] →
    Middle H S first E spill (k + 19 * sigs.length) data cap code [] u.mem →
    slack code.length ≤ heapLimit → u.pc = evalEntry + 10672 →
    Regs (dropLive E e (e + sigs.length)) u.regs → u.regs 14 = out →
    u.regs 15 = word (24 * rows.length) →
    ∀ _pos : 0 < e, ∀ le : e + sigs.length ≤ rows.length + 1,
    (∀ i (lt : i < sigs.length), sigs[i] = (rows[rows.length - (e + i)]'(by omega)).bytes) →
    (∀ v d c, v.pc = evalEntry + 10714 →
      Regs (dropLive E (e + sigs.length) (e + sigs.length)) v.regs → v.regs 14 = out →
      v.regs 15 = word (24 * rows.length) →
      Middle H S first E spill k d c (sigs.foldl (stripped version) code) [] v.mem →
      Served p lib post v) →
    Served p lib post u := by
  intro sigs
  induction sigs with
  | nil => exact fun none => absurd rfl none
  | cons sig sigs ih =>
    intro e k data cap code u _ mid limit pc live r14 r15 pos le each next
    simp only [List.length_cons] at *
    have size : (sig :: sigs).length = sigs.length + 1 := List.length_cons
    have few := le_trans ph.stage.stack.fits ph.stage.stack.small
    refine dropRound ph spend clear (k := k + 19 * sigs.length) (e := e)
      (by rwa [show k + 19 * (sigs.length + 1) = k + 19 * sigs.length + 19 by omega] at mid) limit
      pc live r14 r15 pos (by omega) fun v d c pc live r14 r15 mid2 => ?_
    have head := each 0 (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero] at head
    rw [← head] at mid2
    obtain ⟨pc0, r, m0⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, pc, mem, live, s14, s15⟩ := dropNext (ph.linked mid2.work) live (by omega)
      (by omega)
    refine .code path ?_
    rw [← mem] at mid2
    by_cases done : sigs = []
    · subst done
      rw [ite_eq_left (by simp)] at pc
      exact next t d c pc live (s14.trans r14) (s15.trans r15) mid2
    · have some : 0 < sigs.length := List.length_pos_iff.mpr done
      rw [ite_eq_right (by omega)] at pc
      have total : e + (sigs.length + 1) = e + 1 + sigs.length := by omega
      rw [total] at live next
      refine ih done mid2 ?_ pc live (s14.trans r14) (s15.trans r15) (by omega) (by omega)
        (fun i lt => ?_) next
      · refine le_trans ?_ limit
        have : (stripped version code sig).length ≤ code.length := by
          unfold stripped
          split
          · exact Script.findAndDelete_length_le ..
          · exact le_rfl
        unfold slack
        omega
      · have := each (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        simp only [show e + (i + 1) = e + 1 + i by omega]

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
