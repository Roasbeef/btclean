import BtcLean.Impl.ISA.RV64.CoreWitnessCut
import BtcLean.Impl.ISA.RV64.CoreWitnessFound
import BtcLean.Impl.ISA.RV64.CoreWitnessVerdict

/-!
  # VerifyScript runs a witness program on RV64

  VerifyScript passes the program that it has found to VerifyWitnessProgram.
  The callee works below the frame of VerifyScript.

  Checked claims:
  * The branch is taken by the result of the reference rule.
  * The two script stacks do not change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue Reported)
open BtcLean.Script (SpendError)
open CoreEval (Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' new back : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l need cap cap' version : Nat}
  {rows rows' : List StackRow} {vals : List (Word × Nat × Word)} {program : List UInt8}
  {verdict : Except SpendError Unit} {wrapped : Bool} {g : Nat → Word} {u : State}
  {post : State → Prop}

/-- The variables once the program is known to be there. -/
def usedCells (R : VerifyCall) (version : Nat) (new : Word) (l : Nat) :
    List (Word × Nat × Word) := (16#64, 8, 1) :: foundCells R version new l

/-- Their slots. -/
theorem used_slots :
    cellSlots (usedCells R version new l) = (16#64, 8) :: cellSlots (foundCells R version new l) :=
  rfl

/-- They are apart from everything that the resize changes. -/
theorem usedBelow : Below (usedCells R version new l) := by
  unfold Below Above
  rw [used_slots, found_slots]
  decide

/-- The unlocking script is empty or an error. -/
theorem testUnlock (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (foundCells R version new program.length) out
      cap rows out' cap' rows' temp)
    (site : VerifySite R.ruled (verifyEntry + 1062) u) (value : u.regs 10 = 1)
    (next : ∀ v, VerifySite R.ruled
        (verifyEntry + (if R.sigCode.length = 0 then 1196 else 1080)) v →
      Changes (spots R.sp [(16#64, 8)]) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem (usedCells R version new program.length) out cap
        rows out' cap' rows' temp → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨old, trail, -⟩ := h.trail
  have sig := fixed.sig.now trail
  have clear : Apart (R.sp + 16#64, 8) (R.sig + 28#64, 4) :=
    ((fixed.sig.objectClear R.range (by simp [VerifyCall.ranges])).mono
      (R.slot 16#64 8 (by decide))).mono_right (.at_ (s := (R.sig, 32)) 28#64 4 (by simp))
  have h1 := h.put fixed 16#64 8 (fun m a => X86.StackReads.eight ..) (w := 1) (by decide)
    (by decide) (by
      rw [found_slots]
      decide)
  have keep : Changes (spots R.sp [(16#64, 8)]) u.mem (storeLE 8 u.mem (R.sp + 16#64) 1) :=
    storeLE_changes
  obtain ⟨size, field, kind⟩ : ∃ size, readLE u.mem (R.sig + 28#64) 4 = size ∧
      SizeField R.sigCode.length size := by
    rcases sig.object with ⟨size, inline, -⟩ | ⟨size, -⟩
    · exact ⟨_, size, .inl ⟨rfl, inline⟩⟩
    · exact ⟨_, size, .inr rfl⟩
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1062 := site.pc
  dsimp only at *
  obtain ⟨t, path, pcT, regs, same⟩ := programFound (fixed.linked.work fixed.ses h.work) room
    site.regs value (field_access sig.objectRead sig.even 28#64 4 (by decide) (by decide)) clear
    field kind sig.small
  exact .code path (next t ⟨pcT, regs⟩ (same ▸ keep) (same.symm ▸ h1))

/-- The slots that VerifyWitnessProgram may change. -/
private abbrev runSlots : List (Word × Nat) := [(18446744073709483120#64, 68496)]

/-- The parameters of the call. -/
private def runCall (R : VerifyCall) (g : Nat → Word) (back new : Word) (program : List UInt8) :
    CoreWitness.ProgramCall where
  sp := R.sp + 18446744073709550816#64
  g := g
  back := back
  cell := R.cell
  guard := R.guard
  program := R.sp + 104#64
  data := new
  hash := program
  flags := R.flags
  checker := R.checker
  err := R.err

/-- What the function may change. -/
private theorem run_ranges :
    CoreWitness.programShape.range (runCall R g back new program).sp ::
        (runCall R g back new program).rest =
      spots R.sp runSlots ++ [(R.err, 4)] := by
  simp only [runCall, spots, runSlots, List.map_cons, List.map_nil, FrameShape.range,
    CoreWitness.programShape, CoreWitness.ProgramCall.rest, List.cons_append, List.nil_append]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- Slots above the callee's stack are apart from all of it. -/
private theorem run_apart {os : List (Word × Nat)} (fixed : VerifyFixed p H lib S base start R)
    (gap : ∀ o ∈ runSlots, ∀ z ∈ os, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    ∀ r ∈ spots R.sp runSlots ++ [(R.err, 4)], ∀ z ∈ spots R.sp os, Apart r z := by
  intro r mem z mem'
  rcases List.mem_append.mp mem with mem | mem
  · exact spots_apart gap r mem z mem'
  · exact fixed.errSlots fit r mem z mem'

/-- The variables stay above the callee's whole stack. -/
def Over (vals : List (Word × Nat × Word)) : Prop :=
  ∀ z ∈ cellSlots vals, SlotsApart (18446744073709483120#64, 68496) z ∧
    (z.1 + 68496#64).toNat + z.2 ≤ 69216

/-- The variables of the native branch do. -/
private theorem usedOver : Over (usedCells R version new l) := by
  unfold Over
  rw [used_slots, found_slots]
  decide

/-- The world of the call. -/
private theorem runSetting (fixed : VerifyFixed p H lib S base start R)
    (code : CoreWitness.Linked p base) (plain : R.flags &&& 64#64 = 0) (even : back.toNat % 2 = 0)
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (own : (new, program.length) ∈ temp) (first : (104#64, 8, new) ∈ vals)
    (last : (112#64, 8, new + word program.length) ∈ vals) (small : program.length ≤ 40)
    (bytes : ShaReply.argument m new (word program.length) = program) :
    CoreWitness.ProgramSetting p H lib S base m (runCall R g back new program) := by
  have ranges := run_ranges (R := R) (g := g) (back := back) (new := new) (program := program)
  have full : R.sp = R.sp + 18446744073709550816#64 + 800#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709550816#64) (taken := 800)
    (low := 67696) full (by decide) (by decide) (by decide)
  have start_ := (List.cons.inj ranges).1
  have mem : (new, program.length) ∈ verifyBlocks out cap rows out' cap' rows' temp :=
    List.mem_append_right _ (List.mem_append_right _ own)
  have inS : ∀ r ∈ spots R.sp runSlots ++ [(R.err, 4)], Part r S := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (R.slots (by decide) r mem).trans fixed.frame.inside
    · obtain rfl := List.mem_singleton.mp mem
      exact fixed.errInside
  exact {
    fixed := ⟨fixed.ses, frame, CoreWitness.programShape_calls,
      fun r mem => inS r (List.mem_append_right _ mem),
      List.forall_mem_singleton.mpr (start_ ▸ fixed.errApart.mono (R.slot _ _ (by decide)))⟩
    linked := code
    interpreter := fixed.linked
    guard := fixed.guard
    back := even
    errSome := fixed.errSome
    errEven := fixed.errEven
    plain := plain
    third := fixed.third
    span := fixed.span
    most := fixed.most
    program := by
      rw [ranges]
      exact {
        read := (fixed.ses.stack (fixed.slot 104#64 16 (by decide))).1
        even := (fixed.frame.room fixed.ses).even 104#64 8 (by decide)
        own := h.work.owned (r := (R.sp + 104#64, 16))
          ⟨S, List.mem_cons_self, fixed.slot 104#64 16 (by decide)⟩
        clear := by
          intro r mem
          rcases List.mem_append.mp mem with mem | mem
          · obtain rfl := List.mem_singleton.mp mem
            exact (show SlotsApart (18446744073709483120#64, 68496) (104#64, 16) by decide).spots
          · obtain rfl := List.mem_singleton.mp mem
            exact (fixed.errApart.mono (R.slot 104#64 16 (by decide))).symm
        first := h.cells _ first
        last := by
          change readLE m (R.sp + 104#64 + 8#64) 8 = _
          rw [BitVec.add_assoc]
          exact h.cells _ last
        readData := fixed.ses.readable h.work ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
          mem), .refl⟩
        ownData := Heap.block_owned (h.work.live _ (List.mem_append_left _ mem))
        clearData := fun r own => h.away (inS r own) _ mem
        data := bytes
        small := lt_of_le_of_lt small (by decide) } }

/-- VerifyWitnessProgram returns to its caller in VerifyScript with the
result of the reference rule. The call can come from either witness branch. -/
theorem callProgram (fixed : VerifyFixed p H lib S base start R) (code : CoreWitness.Linked p base)
    (plain : R.flags &&& 64#64 = 0)
    (runs : CoreWitness.ProgramRuns p H lib S base R.cell version wrapped program R.flags
      R.checker R.witness need verdict)
    (h : VerifyStage H S base start R mine (k + need) u.mem vals out cap rows out' cap' rows' temp)
    (over : Over vals) (own : (new, program.length) ∈ temp) (first : (104#64, 8, new) ∈ vals)
    (last : (112#64, 8, new + word program.length) ∈ vals) (small : program.length ≤ 40)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (pc : u.pc = CoreWitness.programEntry) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (top : u.regs 2 = R.sp) (a0 : u.regs 10 = R.witness)
    (a1 : u.regs 11 = word version)
    (a2 : u.regs 12 = R.sp + 104#64) (a3 : u.regs 13 = R.flags) (a4 : u.regs 14 = R.checker)
    (a5 : u.regs 15 = R.err) (a6 : u.regs 16 = CoreWitness.nestedArg wrapped)
    (next : ∀ v status, Reported verdict status → CallSite R.sp u.regs back v →
      v.regs 10 = spendValue verdict → readLE v.mem R.err 4 = status →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have full : R.sp = R.sp + 18446744073709550816#64 + 800#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have fit : ∀ o ∈ cellSlots vals, (o.1 + 68496#64).toNat + o.2 ≤ 69216 := fun o mem =>
    (over o mem).2
  have world := runSetting (g := u.regs) fixed code plain even h own first last small bytes
  refine runs (C := runCall R u.regs back new program) rfl rfl rfl rfl world
    { pc := pc
      link := link
      top := top.trans full
      saved := fun _ _ => rfl
      witnessArg := a0
      versionArg := a1
      programArg := a2
      flagsArg := a3
      checkerArg := a4
      errArg := a5
      work := h.work } a6 fun v status told done => ?_
  obtain ⟨names, trail⟩ := done.trail
  rw [run_ranges] at trail
  have cells : Cells v.mem R.sp vals :=
    h.cells.keeps trail.keeps (fun q own => h.work.owned ⟨S, List.mem_cons_self,
      (R.slots fit q own).trans fixed.frame.inside⟩) (run_apart fixed
        (List.forall_mem_singleton.mpr fun z mem => (over z mem).1) fit)
  have site : CallSite (R.sp + 18446744073709550816#64 + 800#64) u.regs back v := done.site
  rw [← full] at site
  refine next v status told site done.value done.status (h.called fixed trail
    (run_apart fixed (by decide) (by decide)) (fun r own => ?_) cells done.work
      fun b own => .inr own)
  rcases List.mem_append.mp own with own | own
  · exact ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) r own⟩
  · exact ⟨r, by simp [VerifyCall.ranges, List.mem_singleton.mp own], .refl⟩

/-- VerifyWitnessProgram runs for the locking script. -/
theorem runProgram (fixed : VerifyFixed p H lib S base start R) (code : CoreWitness.Linked p base)
    (plain : R.flags &&& 64#64 = 0)
    (runs : CoreWitness.ProgramRuns p H lib S base R.cell version false program R.flags R.checker
      R.witness need verdict) (few : version < 2 ^ 31)
    (h : VerifyStage H S base start R mine (k + need) u.mem
      (usedCells R version new program.length) out cap rows out' cap' rows'
      ((new, program.length) :: temp))
    (small : program.length ≤ 40)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (site : VerifySite R.ruled (verifyEntry + 1196) u)
    (next : ∀ v status, Reported verdict status → VerifySite R.ruled (verifyEntry + 1214) v →
      v.regs 10 = spendValue verdict → readLE v.mem R.err 4 = status →
      VerifyStage H S base start R mine k v.mem (usedCells R version new program.length) out cap
        rows out' cap' rows' ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  have place := h.cells (0#64, 8, R.sp + 104#64) (by simp [usedCells, foundCells])
  dsimp only at place
  rw [BitVec.add_zero] at place
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1196 := site.pc
  dsimp only at *
  obtain ⟨c, path, pc, link, regs, a0, a1, a2, a3, a4, a5, a6, same⟩ := witnessCall
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) site.regs
    (h.cells (52#64, 4, word version) (by simp [usedCells, foundCells])) few place
  rw [← same] at h bytes
  refine .code path (callProgram fixed code plain runs h usedOver List.mem_cons_self
    (by simp [usedCells, foundCells]) (by simp [usedCells, foundCells]) small bytes pc link
    (by decide) (ruledAll regs).1 a0 a1 a2 a3 a4 a5 a6 fun v status told siteV value code h1 => ?_)
  exact next v status told ⟨siteV.pc, backRegs regs siteV ruledOwn⟩ value code h1

end BtcLean.Impl.ISA.RV64.CoreScriptHash
