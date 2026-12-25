import BtcLean.Impl.ISA.X86.WitnessCut
import BtcLean.Impl.ISA.X86.WitnessFound
import BtcLean.Impl.ISA.X86.WitnessProgramKey
import BtcLean.Impl.ISA.X86.WitnessProgramScript

/-!
  # VerifyScript runs a witness program on x86-64

  The unlocking script must be empty. Then VerifyScript calls
  VerifyWitnessProgram with the bytes in its own frame and branches on the
  verdict.

  Checked claims:
  * The branch is taken by the result of the reference rule.
  * The two script stacks do not change.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)

/-- The status word has the code of the error, if there is one. -/
def Reported (verdict : Except SpendError Unit) (status : Word) : Prop :=
  ∀ e, verdict = .error e → status = spendStatus verdict

/-- For the program `program` of version `version` VerifyWitnessProgram has
the result `verdict` and makes at most `need` requests. The program is inside
P2SH if `wrapped` is true. -/
def ProgramRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs : Word) (version : Nat) (wrapped : Bool) (program : List UInt8)
    (flags checker vec : Word) (need : Nat) (verdict : Except SpendError Unit) : Prop :=
  ∀ {C : ProgramCall} {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    C.hash = program → C.flags = flags → C.checker = checker →
    ProgramSetting p H lib S base u.mem fs C →
    ProgramEntry p H S base fs C vec mine (k + need) u (word version) →
    (readLE u.mem (C.sp + 736#64) 4).truncate 8 = (if wrapped then 1#8 else 0#8) →
    (∀ v status, Reported verdict status →
      ProgramDone p H S base u.mem fs C mine k (spendValue verdict) status v →
      Served p lib post v) → Served p lib post u

end BtcLean.Impl.ISA.X86.Witness

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out out' new : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k need cap cap' version : Nat}
  {rows rows' : List StackRow} {program : List UInt8} {wrapped : Bool}
  {verdict : Except SpendError Unit} {u : State} {post : State → Prop}

/-- The variables once the program is known to be there. -/
def usedCells (R : VerifyCall) (had : Word) (version : Nat) (new : Word) (l : Nat) :
    List (Word × Nat × Word) := (8#64, 1, had) :: foundCells R version new l

/-- Their slots. -/
theorem used_slots {had : Word} {l : Nat} :
    cellSlots (usedCells R had version new l) = (8#64, 1) :: cellSlots (foundCells R version new l)
  := rfl

/-- They are apart from everything that the resize changes. -/
theorem usedBelow {had : Word} {l : Nat} : Below (usedCells R had version new l) := by
  unfold Below Above
  rw [used_slots, found_slots]
  decide

/-- The unlocking script is empty or an error. -/
theorem testUnlock (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (foundCells R version new program.length) out
      cap rows out' cap' rows' temp)
    (site : VerifySite fs R (verifyEntry + 1827) u) (value : u.regs 0 = 1)
    (next : ∀ v, VerifySite fs R
        (if R.sigCode.length = 0 then verifyEntry + 1956 else verifyEntry + 1864) v →
      (∀ j ∈ [3, 12, 13], v.regs j = u.regs j) →
      Changes (spots R.sp [(8#64, 1)]) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem (usedCells R 1 version new program.length) out cap
        rows out' cap' rows' temp → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨old, trail, -⟩ := h.trail
  have sig := fixed.sig.now trail
  have small := sig.small
  have clear : Apart (R.sp + 8#64, 1) (R.sig + 28#64, 4) :=
    ((fixed.sig.objectClear R.range (by simp [VerifyCall.ranges])).mono
      (R.slot 8#64 1 (by decide))).mono_right (.at_ (s := (R.sig, 32)) 28#64 4 (by simp))
  have h1 := h.put fixed 8#64 1 (fun m a => StackReads.one ..) (w := 1) (by decide) (by decide) (by
    rw [found_slots]
    decide)
  have keep : Changes (spots R.sp [(8#64, 1)]) u.mem (storeLE 1 u.mem (R.sp + 8#64) 1) :=
    storeLE_changes
  obtain ⟨size, field, kind⟩ : ∃ size, readLE u.mem (R.sig + 28#64) 4 = size ∧
      SizeField R.sigCode.length size := by
    rcases sig.object with ⟨size, inline, -⟩ | ⟨size, -⟩
    · exact ⟨_, size, .inl ⟨rfl, inline⟩⟩
    · exact ⟨_, size, .inr rfl⟩
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, k15⟩, regs, same⟩ := programFound (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room frame value
    (h.cells (72#64, 8, R.sig) (by simp [foundCells, mainCells, VerifyCall.cells]))
    (sig.objectRead.field 28 4 (by decide)) clear field kind small
  exact .code path (next t ⟨pcT, tlsT, path.direction.trans df, k4.trans top, k5.trans frame,
    k15.trans r15⟩ regs (same ▸ keep) (same.symm ▸ h1))

/-- The slots that VerifyWitnessProgram may change. -/
private abbrev runSlots : List (Word × Nat) := [(18446744073709483056#64, 68552)]

/-- The parameters of the call. -/
private def runCall (R : VerifyCall) (g : Nat → Word) (back new : Word) (program : List UInt8) :
    Witness.ProgramCall where
  sp := R.sp + 18446744073709550864#64
  g := g
  back := back
  guard := R.guard
  program := R.sp + 176#64
  data := new
  hash := program
  flags := R.flags
  checker := R.checker
  err := R.err

/-- What the function may change. -/
private theorem run_ranges {g : Nat → Word} {back : Word} :
    Witness.programShape.range (runCall R g back new program).sp ::
        (runCall R g back new program).rest =
      spots R.sp runSlots ++ [(R.err, 4)] := by
  simp only [runCall, spots, runSlots, List.map_cons, List.map_nil, FrameShape.range,
    Witness.programShape, Witness.ProgramCall.rest, List.cons_append, List.nil_append]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- Slots above the callee's stack are apart from all of it. -/
private theorem run_apart {os : List (Word × Nat)} (fixed : VerifyFixed p H lib S base start fs R)
    (gap : ∀ o ∈ runSlots, ∀ z ∈ os, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) :
    ∀ r ∈ spots R.sp runSlots ++ [(R.err, 4)], ∀ z ∈ spots R.sp os, Apart r z := by
  intro r mem z mem'
  rcases List.mem_append.mp mem with mem | mem
  · exact spots_apart gap r mem z mem'
  · exact fixed.errSlots fit r mem z mem'

/-- The verdict fits in the low byte. -/
theorem verdictByte :
    ((spendValue verdict).truncate 8).zeroExtend 64 = spendValue verdict := by
  cases verdict <;> rfl

/-- The variables stay above the callee's whole stack. -/
def Over (vals : List (Word × Nat × Word)) : Prop :=
  ∀ z ∈ cellSlots vals, SlotsApart (18446744073709551592#64, 24) z ∧
    SlotsApart (18446744073709483056#64, 68552) z ∧ (z.1 + 68560#64).toNat + z.2 ≤ 69328

/-- The variables of the native branch do. -/
private theorem usedOver {had : Word} {l : Nat} : Over (usedCells R had version new l) := by
  unfold Over
  rw [used_slots, found_slots]
  decide

/-- The world of the call. -/
private theorem runSetting {g : Nat → Word} {back : Word} {vals : List (Word × Nat × Word)}
    (fixed : VerifyFixed p H lib S base start fs R)
    (code : Witness.Linked p base) (flagsWord : (R.flags.truncate 32).zeroExtend 64 = R.flags)
    (plain : R.flags &&& 64#64 = 0) (user : back.toNat < 2 ^ 47)
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (own : (new, program.length) ∈ temp) (first : (176#64, 8, new) ∈ vals)
    (last : (184#64, 8, new + word program.length) ∈ vals) (small : program.length ≤ 40)
    (bytes : ShaReply.argument m new (word program.length) = program) :
    Witness.ProgramSetting p H lib S base m fs (runCall R g back new program) := by
  have ranges := run_ranges (R := R) (g := g) (back := back) (new := new) (program := program)
  have full : R.sp = R.sp + 18446744073709550864#64 + 752#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709550864#64) (taken := 752)
    (low := 67808) full (by decide) (by decide) (by decide)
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
    fixed := ⟨fixed.ses, ⟨frame.aligned, by
        have := fixed.slot 18446744073709483056#64 68552 (by decide)
        exact (congrArg (Part · S) start_).mpr this⟩, Witness.programShape_usable,
      fun r mem => inS r (List.mem_append_right _ mem),
      List.forall_mem_singleton.mpr (start_ ▸ fixed.errApart.mono (R.slot _ _ (by decide)))⟩
    linked := code
    interpreter := fixed.linked
    guard := fixed.guard
    user := user
    errSome := fixed.errSome
    flagsWord := flagsWord
    plain := plain
    program := by
      rw [ranges]
      exact {
        read := span_part fixed.ses.read (fixed.slot 176#64 16 (by decide)) (by norm_num)
        own := h.work.owned (r := (R.sp + 176#64, 16))
          ⟨S, List.mem_cons_self, fixed.slot 176#64 16 (by decide)⟩
        clear := by
          intro r mem
          rcases List.mem_append.mp mem with mem | mem
          · obtain rfl := List.mem_singleton.mp mem
            exact (show SlotsApart (18446744073709483056#64, 68552) (176#64, 16) by decide).spots
          · obtain rfl := List.mem_singleton.mp mem
            exact (fixed.errApart.mono (R.slot 176#64 16 (by decide))).symm
        first := h.cells _ first
        last := by
          change readLE m (R.sp + 176#64 + 8#64) 8 = _
          rw [BitVec.add_assoc]
          exact h.cells _ last
        readData := fixed.ses.readable h.work ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
          mem), .refl⟩ (lt_of_le_of_lt small (by decide))
        ownData := Heap.block_owned (h.work.live _ (List.mem_append_left _ mem))
        clearData := fun r own => h.away (inS r own) _ mem
        data := bytes
        small := lt_of_le_of_lt small (by decide) } }

/-- VerifyWitnessProgram returns to its caller in VerifyScript with the
result of the reference rule. The call can come from either witness branch. -/
theorem callProgram {vals : List (Word × Nat × Word)} {g : Nat → Word} {back : Word}
    (fixed : VerifyFixed p H lib S base start fs R) (code : Witness.Linked p base)
    (flagsWord : (R.flags.truncate 32).zeroExtend 64 = R.flags) (plain : R.flags &&& 64#64 = 0)
    (runs : Witness.ProgramRuns p H lib S base fs version wrapped program R.flags R.checker
      R.witness need verdict) (word32 : version < 2 ^ 32)
    (nested : (readLE heap (R.sp + 18446744073709551600#64) 4).truncate 8 =
      if wrapped then 1#8 else 0#8)
    (h : VerifyStage H S base start R mine (k + need) m vals out cap rows out' cap' rows' temp)
    (over : Over vals) (own : (new, program.length) ∈ temp) (first : (176#64, 8, new) ∈ vals)
    (last : (184#64, 8, new + word program.length) ∈ vals) (small : program.length ≤ 40)
    (bytes : ShaReply.argument m new (word program.length) = program)
    (keep : Changes (spots R.sp [(18446744073709551600#64, 16)]) m heap)
    (call : Calling (R.sp + 18446744073709551600#64) fs g heap Witness.programEntry back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (r7 : u.regs 7 = R.witness)
    (r6 : u.regs 6 = word version) (r2 : u.regs 2 = R.sp + 176#64) (r1 : u.regs 1 = R.flags)
    (r8 : u.regs 8 = R.checker) (r9 : u.regs 9 = R.err)
    (next : ∀ v, CallSite (R.sp + 18446744073709551600#64) fs g back v →
      v.regs 0 = spendValue verdict → Witness.Reported verdict (readLE v.mem R.err 4) →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have mem : (new, program.length) ∈ verifyBlocks out cap rows out' cap' rows' temp :=
    List.mem_append_right _ (List.mem_append_right _ own)
  have place : R.sp + 18446744073709551600#64 - 8 = R.sp + 18446744073709551592#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  have keepU : Changes (spots R.sp [(18446744073709551592#64, 24)]) m u.mem := by
    have wide : Changes (spots R.sp [(18446744073709551600#64, 16),
        (18446744073709551592#64, 8)]) m heap := keep.mono (by simp [spots])
    have whole := StackReads.spot (k := 8) (v := back) wide 18446744073709551592#64 (by decide)
    rw [call.mem, place]
    exact StackBlock.spots_cover whole (by decide)
  have fit : ∀ o ∈ cellSlots vals, (o.1 + 68560#64).toNat + o.2 ≤ 69328 := fun o mem =>
    (over o mem).2.2
  have h2 := h.changes fixed keepU (by decide) (by decide) (h.cells.changes keepU
    (spots_apart (List.forall_mem_singleton.mpr fun z mem => (over z mem).1)))
  have bytesU : ShaReply.argument u.mem new (word program.length) = program := by
    have value : (word program.length).toNat = program.length := Counts.value (by omega)
    refine ((Heap.Keeps.changes keepU fun r own => h.work.owned ⟨S, List.mem_cons_self,
      (R.slots (by decide) r own).trans fixed.frame.inside⟩).argument ?_ ?_).trans bytes
    · rw [value]
      exact Heap.block_owned (h.work.live _ (List.mem_append_left _ mem))
    · rw [value]
      exact Clear.apart (r := (new, program.length)) fun r own =>
        h.away ((R.slots (by decide) r own).trans fixed.frame.inside) _ mem
  have world := runSetting (g := u.regs) fixed code flagsWord plain user h2 own first last small
    bytesU
  have zero : R.sp + 18446744073709550864#64 + 728#64 = u.regs 4 := by
    rw [call.top, place, BitVec.add_assoc]
    rfl
  refine runs rfl rfl rfl world
    { pc := call.pc
      top := zero.symm
      tls := call.tls
      direction := df
      saved := fun _ _ => rfl
      link := (congrArg (readLE u.mem · 8) zero).trans call.link
      witnessArg := r7
      versionArg := by rw [r6, Counts.low word32]
      programArg := r2
      flagsArg := by rw [r1, flagsWord]; rfl
      checkerArg := r8
      errArg := r9
      work := h2.work } ?_ fun v status reported done => ?_
  · refine Eq.trans (congrArg (BitVec.truncate 8) ?_) nested
    have slot : R.sp + 18446744073709550864#64 + 736#64 = R.sp + 18446744073709551600#64 := by
      rw [BitVec.add_assoc]
      rfl
    refine (congrArg (readLE u.mem · 4) slot).trans ?_
    rw [call.mem, place]
    exact (storeLE_changes (n := 8)).read (.single (show
      SlotsApart (18446744073709551592#64, 8) (18446744073709551600#64, 4) by
        decide).spots.reads)
  obtain ⟨names, trail⟩ := done.trail
  rw [run_ranges] at trail
  have cells : Cells v.mem R.sp vals :=
    h2.cells.keeps trail.keeps (fun q own => h2.work.owned ⟨S, List.mem_cons_self,
      (R.slots fit q own).trans fixed.frame.inside⟩) (run_apart fixed
        (List.forall_mem_singleton.mpr fun z mem => (over z mem).2.1) fit)
  refine next v ?_ done.value (done.status.symm ▸ reported) (h2.called fixed trail
    (run_apart fixed (by decide) (by decide)) (fun r own => ?_) cells done.work
      fun b own => .inr own)
  · have site := done.site
    exact ⟨site.pc, site.top.trans (by simp only [runCall]; rw [BitVec.add_assoc]; rfl),
      fun j mem => (site.kept j mem).trans (call.kept j mem), site.tls, site.direction⟩
  · rcases List.mem_append.mp own with own | own
    · exact ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) r own⟩
    · exact ⟨r, by simp [VerifyCall.ranges, List.mem_singleton.mp own], .refl⟩

/-- VerifyWitnessProgram runs and its verdict decides the branch. -/
theorem runProgram (fixed : VerifyFixed p H lib S base start fs R) (code : Witness.Linked p base)
    (flagsWord : (R.flags.truncate 32).zeroExtend 64 = R.flags) (plain : R.flags &&& 64#64 = 0)
    (runs : Witness.ProgramRuns p H lib S base fs version false program R.flags R.checker
      R.witness need verdict) (word32 : version < 2 ^ 32)
    (h : VerifyStage H S base start R mine (k + need) u.mem
      (usedCells R 1 version new program.length) out cap rows out' cap' rows'
      ((new, program.length) :: temp))
    (small : program.length ≤ 40)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (site : VerifySite fs R (verifyEntry + 1956) u)
    (next : ∀ v, VerifySite fs R
        (if spendValue verdict = 0 then verifyEntry + 1751 else verifyEntry + 2020) v →
      (∀ j ∈ [3, 12, 13], v.regs j = u.regs j) →
      Witness.Reported verdict (readLE v.mem R.err 4) →
      VerifyStage H S base start R mine k v.mem
        (usedCells R (spendValue verdict) version new program.length) out cap rows out' cap' rows'
        ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, c7, c6, c2, c1, c8, c9⟩ := witnessCall (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room top frame r15 (checker := R.checker)
    (wit := R.witness) (flags := R.flags) (version := word version) (fun v mem => h.cells v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;>
        simp [usedCells, foundCells, mainCells, VerifyCall.cells]))
  have keep : Changes (spots R.sp [(18446744073709551600#64, 16)]) m (pushedFalse m R.sp) := by
    unfold pushedFalse
    exact StackBlock.spots_cover (os := [(18446744073709551600#64, 8)]) (by spot_changes)
      (by decide)
  refine .code path (callProgram fixed code flagsWord plain runs word32
    pushedByte h usedOver List.mem_cons_self
    (by simp [usedCells, foundCells]) (by simp [usedCells, foundCells]) small bytes keep call
    (path.direction.trans df) (by decide) c7 (c6.trans (Counts.low word32)) c2
    (c1.trans flagsWord) c8 c9 fun v site value status h3 => ?_)
  obtain ⟨pcV, topV, keptV, tlsV, dfV⟩ := site
  obtain ⟨v3, v5, v12, v13, -, v15⟩ := calleeSaved_all.mp keptV
  obtain ⟨pcW, g2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV
  have low : (g2 0).truncate 8 = (spendValue verdict).truncate 8 := congrArg _ value
  obtain ⟨-, w, path2, pcW, tlsW, w4, regs, memW⟩ := witnessReturn (f := f2) (r := g2) (fs := fs2)
    (fixed.linked.work fixed.ses h3.work) room topV (v5.trans frame) low
    (by cases verdict <;> simp [spendValue])
  have h4 := (h3.forget (news := foundCells R version new program.length)
    fun v mem => List.mem_cons_of_mem _ mem).put fixed 8#64 1 (fun m a => StackReads.one ..)
      (w := g2 0) (by decide) (by decide) (by
        rw [found_slots]
        decide)
  rw [← memW, value, verdictByte] at h4
  refine .code path2 (next w ⟨pcW.trans ?_, tlsW, path2.direction.trans dfV, w4,
    (regs 5 (by simp)).trans (v5.trans frame), (regs 15 (by simp)).trans (v15.trans r15)⟩
    (List.forall_mem_cons.mpr ⟨(regs 3 (by simp)).trans v3,
      List.forall_mem_cons.mpr ⟨(regs 12 (by simp)).trans v12,
        List.forall_mem_singleton.mpr ((regs 13 (by simp)).trans v13)⟩⟩) (by
      rw [memW, fixed.statusPut _ _ (by decide)]
      exact status) h4)
  cases verdict <;> rfl

end BtcLean.Impl.ISA.X86.ScriptHash
